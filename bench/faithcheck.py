"""Measure leanpaper's faithfulness check with corrupted wordings.

    python bench/faithcheck.py proofs.json [more.json ...]

Takes proofs saved with `leanpaper.py --json` whose LLM wording is in the
cache (it makes no LLM call), and for every worded sentence the check
accepts, makes each kind of error an LLM could make while rewording:

* number:   change a number of the Lean step (3 -> 4);
* negation: drop a negation (\\neq -> =, "not" -> "");
* relation: weaken or strengthen a relation (\\le <-> <);
* variable: rename a variable of the Lean step everywhere (x -> w);
* type:     drop the number system of a declared variable (x \\in \\mathbb{N} -> x);
* modulus:  drop the modulus (\\pmod{4}, \\bmod 4, \\mathbb{Z}/4\\mathbb{Z}).

A corruption counts only if it changes something the Lean step contains:
the sentence is then wrong. It prints, per kind, how many wrong sentences the
check flags, and how many correct sentences it flags (false alarms).
"""
import json
import random
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import leanpaper as lp  # noqa: E402


def no_llm(*a, **k):
    raise RuntimeError("not cached")


def math_spans(t):
    return [(m.start(), m.end()) for m in re.finditer(r"\$\$.*?\$\$|\$[^$]*\$", t, re.S)]


def in_math(t, i):
    return any(a <= i < b for a, b in math_spans(t))


def mutate(kind, text, req, rng):
    """One corrupted version of `text`, or None if this kind does not apply."""
    if kind == "number":
        nums = [m for m in re.finditer(r"(?<![\w.^_{])\d+(?![\w.])", text)
                if in_math(text, m.start()) and m.group() in req["nums"]]
        if not nums:
            return None
        m = rng.choice(nums)
        v = m.group()
        new = str(int(v) + 1)
        # every occurrence: a consistent error, which the presence test can see
        return re.sub(r"(?<![\w.^_{])" + v + r"(?![\w.])", new, text)
    if kind == "negation":
        if not req["neg"]:
            return None
        subs = [(r"\\neq\b|\\ne\b", "="), (r"\\notin\b", r"\\in"), (r"\\nmid\b", r"\\mid"), (r"\\neg\s*", ""),
                (r"\bnot\s+", ""), (r"\bcannot\b", "can"), (r"≠", "=")]
        out = text
        for pat, rep in subs:
            out = re.sub(pat, lambda m: rep, out)
        return out if out != text else None
    if kind == "relation":
        if not req["rels"] & {"le", "lt"}:
            return None
        swap = {r"\le": "<", r"\leq": "<", r"\ge": ">", r"\geq": ">", "<": r"\le ", ">": r"\ge ", "≤": "<", "≥": ">"}
        pat = r"\\leq?\b|\\geq?\b|(?<![\\<>=-])[<>](?![=])|[≤≥]"
        out = re.sub(pat, lambda m: swap.get(m.group(), m.group()) if in_math(text, m.start()) else m.group(), text)
        return out if out != text else None
    if kind == "variable":
        vs = sorted(v for v in req["vars"] if re.fullmatch(r"[a-zA-Z]", v))
        if not vs:
            return None
        v = rng.choice(vs)
        fresh = next(c for c in "wqrtuvzk" if c not in req["vars"] and not re.search(r"(?<![\\\w])" + c + r"(?!\w)", text))
        out = re.sub(r"(?<![\\\w])" + v + r"(?![\w])", lambda m: fresh if in_math(text, m.start()) else m.group(), text)
        return out if out != text else None
    if kind == "type":
        if not req["sets"]:
            return None
        out = re.sub(r"\s*\\in\s*\\mathbb\s*\{?[NZQRC]\}?", "", text)
        out = re.sub(r"\b(?:natural numbers?|integers?|real numbers?|rationals?|complex numbers?)\b\s*", "", out)
        out = re.sub(r"\\mathbb\s*\{?[NZQRC]\}?", "", out)
        return out if out != text else None
    if kind == "modulus":
        if not req["mod"]:
            return None
        out = re.sub(r"\s*\\pmod\s*\{[^}]*\}|\s*\\bmod\s*\S+|\s*\(?mod\s*\d+\)?|\s*in\s*\$?\\mathbb\{Z\}/\d+\\mathbb\{Z\}\$?", "", text)
        return out if out != text else None
    raise ValueError(kind)


KINDS = ["number", "negation", "relation", "variable", "type", "modulus"]


def main(paths):
    subprocess.run = no_llm
    rng = random.Random(0)
    stats = {k: [0, 0] for k in KINDS}
    total = alarms = 0
    for path in paths:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        sks = [lp.Skeleton(d, d["_source"].encode("utf-8")) for d in data]
        refs = lp.page_labels([sk.data["decl"] for sk in sks])
        for sk in sks:
            try:
                lp.polish(sk, lp.DEFAULT_LLM, refs=refs)
            except RuntimeError:
                print(f"skip {sk.data['decl']}: wording not cached", file=sys.stderr)
                continue
            for x in sk.all_items + sk.all_sections:
                if x.text is None:
                    continue
                total += 1
                if x.missing:
                    alarms += 1
                    continue
                original = x.text
                for kind in KINDS:
                    req = lp.requirements_of(sk, x)
                    bad = mutate(kind, original, req, rng)
                    if not bad or bad == original:
                        continue
                    stats[kind][0] += 1
                    stats[kind][1] += bool(lp.check_entry(sk, x, bad, refs))
    print(f"{total} worded sentences; the check flags {alarms} of them as they are ({alarms / max(total, 1):.1%}).")
    print(f"{'error':10} {'wrong sentences':>16} {'flagged':>8} {'rate':>6}")
    for k in KINDS:
        n, d = stats[k]
        print(f"{k:10} {n:16} {d:8} {d / n if n else 0:6.0%}")


if __name__ == "__main__":
    main(sys.argv[1:])
