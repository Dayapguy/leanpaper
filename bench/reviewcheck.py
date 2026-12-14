"""Measure leanpaper's LLM review with corrupted wordings that keep every symbol.

    python bench/reviewcheck.py proofs.json[:leanaudit.json] [more ...] [--per 4] [--jobs 4] [--out r.json]

Takes proofs saved with `leanpaper.py --json` whose wording is in the cache
(give the leanaudit JSON the page was made with, so the cached wording is
found). For each theorem it

1. reviews the wording as it is: every objection there is a candidate false
   alarm (or a real problem; read them, the script saves them with --out);
2. plants errors the symbol check cannot see, in a few sentences the review
   accepted, and reviews again. One review call per theorem and round.

Errors (each keeps the variables, numbers, number systems and relation class):

* direction:  flip one inequality (≤ -> ≥, < -> >, "at most" -> "at least");
* operator:   one binary + becomes -, or - becomes +;
* word:       even <-> odd, positive <-> negative, minimum <-> maximum, ...;
* quantifier: "for all" <-> "for some", "there exists" -> "for every";
* citation:   cite another hypothesis of the same goal ((h1) -> (h2));
* added:      add a reason Lean never gives (", since $x$ is prime").

A planted error counts as caught if the review objects to that sentence.
Each review is one LLM call: about 2 calls per theorem.
"""
import argparse
import json
import random
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import leanpaper as lp  # noqa: E402

KINDS = ["direction", "operator", "word", "quantifier", "citation", "added"]


def math_spans(t):
    return [(m.start(), m.end()) for m in re.finditer(r"\$\$.*?\$\$|\$[^$]*\$", t, re.S)]


def in_math(t, i):
    return any(a <= i < b for a, b in math_spans(t))


def replace_one(text, pat, fn, rng, math=None):
    """Replace one random match of `pat` (in math, outside it, or anywhere)."""
    ms = [m for m in re.finditer(pat, text) if math is None or in_math(text, m.start()) == math]
    if not ms:
        return None
    m = rng.choice(ms)
    new = fn(m)
    return None if new == m.group() else text[:m.start()] + new + text[m.end():]


FLIP = {r"\le": r"\ge", r"\leq": r"\geq", r"\ge": r"\le", r"\geq": r"\leq", r"\leqslant": r"\geqslant",
        r"\geqslant": r"\leqslant", r"\lt": r"\gt", r"\gt": r"\lt", "<": ">", ">": "<", "≤": "≥", "≥": "≤"}
FLIP_WORDS = {"at most": "at least", "at least": "at most", "less than": "greater than",
              "greater than": "less than", "smaller": "larger", "larger": "smaller"}
WORDS = {"even": "odd", "odd": "even", "positive": "negative", "negative": "positive", "minimum": "maximum",
         "maximum": "minimum", "increasing": "decreasing", "decreasing": "increasing", "nonnegative": "nonpositive",
         "nonpositive": "nonnegative", "upper": "lower", "lower": "upper", "left": "right", "right": "left",
         "smallest": "largest", "largest": "smallest", "injective": "surjective", "surjective": "injective"}
QUANT = [(r"\bfor all\b", "for some"), (r"\bfor every\b", "for some"), (r"\bfor each\b", "for some"),
         (r"\bfor any\b", "for some"), (r"\\forall\b", r"\\exists"), (r"\bthere (?:exists|is)\b", "for every"),
         (r"\bfor some\b", "for all"), (r"\\exists\b", r"\\forall"), (r"\bevery\b", "some")]
ADDED = [", since ${v}$ is prime", " (note that ${v}$ is a perfect square)", ", because ${v}$ is odd",
         ", by the induction hypothesis"]


def prop_labels(sk, x):
    st = x.step if isinstance(x, lp.Item) else x.goal_step
    if not st or not st.get("before"):
        return []
    return [h["name"] for h in st["before"][0].get("hyps", []) if h["prop"] and not h["name"].endswith("✝")]


def mutate(kind, sk, x, text, rng):
    if kind == "direction":
        pat = r"\\(?:leqslant|geqslant|leq|geq|le|ge|lt|gt)\b|(?<![\\<>=\-|])[<>](?![=<>|])|[≤≥]"
        out = replace_one(text, pat, lambda m: FLIP[m.group()], rng, math=True)
        return out or replace_one(text, r"\b(?:" + "|".join(FLIP_WORDS) + r")\b",
                                  lambda m: FLIP_WORDS[m.group()], rng, math=False)
    if kind == "operator":
        return replace_one(text, r"(?<=[\w)}\]])\s?[+\-](?=\s?[\w(\\{])",
                           lambda m: m.group().replace("+", "\0").replace("-", "+").replace("\0", "-"), rng, math=True)
    if kind == "word":
        return replace_one(text, r"(?<!\\)\b(?:" + "|".join(WORDS) + r")\b", lambda m: WORDS[m.group()], rng)
    if kind == "quantifier":
        for pat, rep in QUANT:
            out = replace_one(text, pat, lambda m: rep, rng)
            if out:
                return out
        return None
    if kind == "citation":
        labels = prop_labels(sk, x)
        cited = [m for m in re.finditer(r"\((\w[\w']*)\)", text) if m.group(1) in labels]
        if not cited or len(labels) < 2:
            return None
        m = rng.choice(cited)
        other = rng.choice([l for l in labels if l != m.group(1)])
        return text[:m.start(1)] + other + text[m.end(1):]
    if kind == "added":
        vs = sorted(v for v in lp.requirements_of(sk, x)["vars"] if re.fullmatch(r"[a-zA-Z]", v))
        if not vs or text.rstrip().endswith("$$"):
            return None
        stop = [i for i, c in enumerate(text) if c == "." and not in_math(text, i)]
        if not stop:
            return None
        forms = ADDED if not any(re.search("induct", (y.text or y.template), re.I)
                                 for y in sk.all_items + sk.all_sections) else ADDED[:3]
        add = rng.choice(forms).replace("{v}", rng.choice(vs))
        return text[:stop[-1]] + add + text[stop[-1]:]
    raise ValueError(kind)


def load(spec):
    drive = spec[:2] if re.match(r"^[A-Za-z]:[\\/]", spec) else ""
    path, _, audit = spec[len(drive):].partition(":")
    path = drive + path
    au = lp.load_audit(Path(audit)) if audit else None
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    sks = [lp.Skeleton(d, d["_source"].encode("utf-8")) for d in data]
    for sk in sks:
        sk.audit_notes = lp.statement_notes(lp.audit_for(au, sk.data["decl"])) if au else []
    return sks


def objections(sk):
    return {x.id: list(x.review) for x in sk.all_items + sk.all_sections if x.review}


def run_theorem(sk, refs, cmd, per, seed):
    rng = random.Random(seed)
    stmt = lp.polish(sk, lp.DEFAULT_LLM, refs=refs)
    if stmt is None:
        return None
    worded = [x for x in sk.all_items + sk.all_sections if x.text is not None]
    if not lp.review(sk, stmt, cmd, refs):
        return None
    clean = objections(sk)
    rec = {"decl": sk.data["decl"], "sentences": len(worded), "statement": stmt,
           "clean_statement_objections": sk.stmt_review,
           "clean_objections": [{"id": i, "wording": next(x.text for x in worded if x.id == i), "objections": o}
                                for i, o in clean.items()], "planted": []}
    cands = [x for x in worded if x.id not in clean and not x.missing]
    budget = min(6, max(1, len(cands) // 4)) if per is None else per
    kinds = KINDS[:]
    rng.shuffle(kinds)
    used = set()
    for kind in kinds:
        if len(rec["planted"]) >= budget:
            break
        opts = [x for x in cands if x.id not in used]
        rng.shuffle(opts)
        for x in opts:
            bad = mutate(kind, sk, x, x.text, rng)
            if bad and bad != x.text:
                used.add(x.id)
                rec["planted"].append({"id": x.id, "kind": kind, "original": x.text, "corrupted": bad,
                                       "symbol_check": lp.check_entry(sk, x, bad, refs)})
                break
    if not rec["planted"]:
        return rec
    originals = {}
    for p in rec["planted"]:
        x = next(y for y in worded if y.id == p["id"])
        originals[x.id] = x.text
        x.text = p["corrupted"]
    ok = lp.review(sk, stmt, cmd, refs)
    after = objections(sk)
    for x in worded:
        if x.id in originals:
            x.text = originals[x.id]
    if not ok:
        rec["planted"] = []
        return rec
    for p in rec["planted"]:
        p["caught"] = p["id"] in after
        p["objection"] = after.get(p["id"], [])
    rec["collateral"] = [{"id": i, "objections": o} for i, o in after.items()
                         if i not in clean and i not in originals]
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("specs", nargs="+")
    ap.add_argument("--per", type=int, help="errors per theorem (default: a quarter of the sentences, 1 to 6)")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--cmd", default=lp.DEFAULT_REVIEW_LLM)
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    jobs = []
    for spec in a.specs:
        sks = load(spec)
        refs = lp.page_labels([sk.data["decl"] for sk in sks])
        jobs += [(sk, refs, i) for i, sk in enumerate(sks)]
    with ThreadPoolExecutor(a.jobs) as ex:
        recs = [r for r in ex.map(lambda j: run_theorem(j[0], j[1], a.cmd, a.per, j[2]), jobs) if r]
    if a.out:
        a.out.write_text(json.dumps(recs, ensure_ascii=False, indent=1), encoding="utf-8")
    n = sum(r["sentences"] for r in recs)
    flagged = sum(len(r["clean_objections"]) for r in recs)
    print(f"{len(recs)} theorems, {n} worded sentences. The review objects to {flagged} of them as they are "
          f"({flagged / max(n, 1):.1%}) and to {sum(bool(r['clean_statement_objections']) for r in recs)} statements.")
    print(f"{'error':11} {'planted':>8} {'review':>7} {'symbol check':>13} {'either':>7}")
    tot = [0, 0, 0, 0]
    for k in KINDS:
        ps = [p for r in recs for p in r["planted"] if p["kind"] == k and "caught" in p]
        c = sum(p["caught"] for p in ps)
        s = sum(bool(p["symbol_check"]) for p in ps)
        e = sum(p["caught"] or bool(p["symbol_check"]) for p in ps)
        tot = [tot[0] + len(ps), tot[1] + c, tot[2] + s, tot[3] + e]
        print(f"{k:11} {len(ps):8} {c:7} {s:13} {e:7}")
    print(f"{'all':11} {tot[0]:8} {tot[1]:7} {tot[2]:13} {tot[3]:7}")
    coll = sum(len(r.get("collateral", [])) for r in recs)
    print(f"New objections to untouched sentences in the corrupted runs: {coll}")


if __name__ == "__main__":
    main()
