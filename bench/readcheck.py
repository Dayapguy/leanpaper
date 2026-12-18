"""Does the reader check notice a garbled sketch step? Plant one, ask it again.

    python bench/readcheck.py PAGE.json[:audit.json] [more ...] [--per-kind 5] [--seed 1] [--out R.json]

Takes sketches with key steps from the cache of leanpaper.py (run it on the pages first),
corrupts one step of each in one of three ways, and runs the reader check on the copy:

- formula: the longest formula of the step is cut in the middle (an unfinished formula);
- repeat: the sentence stops half-way and starts over (a broken, repeated sentence);
- name: a Lean hypothesis name stands in for a reason ("by hfx₁ and this").

A plant counts as caught when the reader objects to the corrupted step.
"""
import copy
import json
import random
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import leanpaper as lp  # noqa: E402
from reviewcheck import load  # noqa: E402

KINDS = ("formula", "repeat", "name")


def corrupt(text, kind):
    if kind == "formula":
        spans = list(re.finditer(r"\$[^$]{8,}\$", text))
        if not spans:
            return None
        m = max(spans, key=lambda m: len(m.group()))
        body = m.group()[1:-1]
        return text[:m.start()] + "$" + body[:len(body) // 2].rstrip("\\ {") + "$" + text[m.end():]
    if kind == "repeat":
        words = text.split(" ")
        if len(words) < 12:
            return None
        return " ".join(words[:len(words) // 2]) + " " + " ".join(words[:len(words) // 3])
    if kind == "name":
        return "By hfx₁ and this, " + text[0].lower() + text[1:]


def main(args):
    opts = {"--per-kind": "5", "--seed": "1", "--out": None}
    specs = []
    it = iter(args)
    for a in it:
        if a in opts:
            opts[a] = next(it)
        else:
            specs.append(a)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    pool = []
    real_run = subprocess.run
    subprocess.run = no_llm
    try:
        for spec in specs:
            sks = load(spec)
            refs = lp.page_labels([sk.data["decl"] for sk in sks])
            for sk in sks:
                stmt = lp.word_theorem(sk, refs)
                if sk.summary and sk.summary["steps"]:
                    pool.append((sk, stmt, refs))
    finally:
        subprocess.run = real_run
    rng = random.Random(int(opts["--seed"]))
    rng.shuffle(pool)
    per = int(opts["--per-kind"])
    jobs, used = [], set()
    for kind in KINDS:
        for sk, stmt, refs in pool:
            if sum(j[0] == kind for j in jobs) >= per:
                break
            if id(sk) in used:
                continue
            idx = [i for i, s in enumerate(sk.summary["steps"]) if corrupt(s["text"], kind)]
            if not idx:
                continue
            i = rng.choice(idx)
            jobs.append((kind, sk, stmt, refs, i))
            used.add(id(sk))
    results, caught, collateral = [], {k: 0 for k in KINDS}, 0
    for kind, sk, stmt, refs, i in jobs:
        bad = copy.copy(sk)
        bad.summary = copy.deepcopy(sk.summary)
        for s in bad.summary["steps"]:
            s["review"] = []
        bad.summary["idea_review"] = []
        before = bad.summary["steps"][i]["text"]
        bad.summary["steps"][i]["text"] = corrupt(before, kind)
        if not lp.read_summary(bad, stmt, lp.DEFAULT_REVIEW_LLM, refs):
            print(f"{kind:8} {sk.data['decl'][:40]}: no answer")
            continue
        hit = bool(bad.summary["steps"][i]["review"])
        other = sum(len(s["review"]) for j, s in enumerate(bad.summary["steps"]) if j != i) \
            + len(bad.summary["idea_review"])
        caught[kind] += hit
        collateral += other
        results.append({"kind": kind, "decl": sk.data["decl"], "step": i + 1, "planted": bad.summary["steps"][i]["text"],
                        "caught": hit, "objection": bad.summary["steps"][i]["review"], "other_objections": other})
        print(f"{kind:8} {sk.data['decl'][:40]:40} step {i + 1}: {'caught' if hit else 'MISSED'}"
              f"{f' (+{other} elsewhere)' if other else ''}")
    n = {k: sum(r["kind"] == k for r in results) for k in KINDS}
    print("\n" + ", ".join(f"{k} {caught[k]}/{n[k]}" for k in KINDS)
          + f"; objections to other parts of the planted sketches: {collateral}")
    if opts["--out"]:
        Path(opts["--out"]).write_text(json.dumps(results, ensure_ascii=False, indent=1), encoding="utf-8")


def no_llm(*a, **k):
    raise RuntimeError("not cached: run leanpaper.py on this page first")


if __name__ == "__main__":
    main(sys.argv[1:])
