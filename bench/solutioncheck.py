"""Compare the proof sketches of a page with a reference solution written by a person.

    python bench/solutioncheck.py SOLUTIONS.json PAGE.json[:audit.json] [more ...] [--control] [--out R.json]

SOLUTIONS.json maps a key to {"problem": ..., "solution": ...}; a page is matched to the key
that its file name contains (Putnam1962A3.json -> "1962A3"). A judge LLM lists the key ideas
of the reference solution and says, for each, whether the page's sketches convey it, only the
full proof does, the page proves that part another way, or it is missing; it also rates how
well the sketches alone explain why the result holds, and lists mathematical errors.

--control pairs each page with the reference solution of another problem: the judge should
then find the ideas missing. The pages' wording, checks and sketches come from the cache of
leanpaper.py (run it on the pages first).
"""
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import leanpaper as lp  # noqa: E402
from reviewcheck import load  # noqa: E402

JUDGE_RULES = """You compare a computer-generated paper proof with a reference solution written by a person.

The page proves a competition problem. It was written from a Lean 4 formalization, so its statement may be phrased differently from the problem, and its proof may follow another route than the reference solution. The page has, in order, theorems and lemmas; for a long proof the reader first sees a sketch (an idea paragraph and key steps), with the full proof folded below it; a short proof is shown in full.

Do this:
1. List the key ideas of the reference solution: the 2 to 5 things a reader must grasp to see why the result is true (not routine computations).
2. For each key idea, say where the page conveys it:
   - "sketch": a sketch, or a short proof shown in full, states it clearly enough that a reader would get it;
   - "full_only": only the folded full proof contains it;
   - "other_route": the page establishes that part of the argument by a different idea (say which);
   - "absent": the page neither contains it nor replaces it.
3. "route": "same", "partly" or "different": does the page's proof follow the reference solution's approach?
4. "explains": rate 1 to 5 how well a mathematician who reads only the statements, the sketches and the short proofs would see why the result is true (5: as well as from the reference solution; 3: the outline is clear but a central point is only asserted; 1: they would not see why). Give the reason in "explains_why" and, in "missing", what such a reader would still need.
5. "errors": mathematical errors in the statements, sketches or short proofs (not in the reference). Use an empty list if there are none.

Answer with one JSON object and nothing else:
{"key_ideas": [{"idea": "...", "on_page": "sketch|full_only|other_route|absent", "note": "..."}], "route": "same|partly|different", "explains": <1-5>, "explains_why": "...", "missing": "...", "errors": [{"where": "...", "problem": "..."}]}"""

DEFAULT_JUDGE = lp.DEFAULT_REVIEW_LLM


def page_view(sks, refs):
    """What a reader sees: statements, sketches, short proofs in full; and the folded full proofs."""
    shown, folded = [], []
    for sk in sks:
        stmt = lp.word_theorem(sk, refs)
        label = refs.get(sk.data["decl"], "Theorem")
        sentences = [o["text"] for o in lp.outline(sk, refs)]
        entry = {"label": label, "statement": stmt or sk.data["signature"]}
        if sk.summary:
            entry["sketch"] = {"idea": sk.summary["idea"], "key_steps": [s["text"] for s in sk.summary["steps"]]}
            if not sk.summary["steps"]:
                entry["proof"] = sentences
            else:
                folded.append({"label": label, "full_proof": sentences})
        else:
            entry["proof"] = sentences
        shown.append(entry)
    return shown, folded


def judge(ref, shown, folded, cmd):
    prompt = (JUDGE_RULES + "\n\nPROBLEM:\n" + ref["problem"] + "\n\nREFERENCE SOLUTION:\n" + ref["solution"]
              + "\n\nTHE PAGE, AS A READER SEES IT FIRST:\n" + json.dumps(shown, ensure_ascii=False, indent=1)
              + "\n\nTHE FOLDED FULL PROOFS:\n" + json.dumps(folded, ensure_ascii=False, indent=0))
    return lp.ask_llm(prompt, cmd, "compare with the reference solution", 900, keys=("key_ideas", "explains"))


def main(args):
    control = "--control" in args
    out = None
    if "--out" in args:
        i = args.index("--out")
        out = Path(args[i + 1])
        args = args[:i] + args[i + 2:]
    args = [a for a in args if a != "--control"]
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sols = json.loads(Path(args[0]).read_text(encoding="utf-8"))
    pages = []
    for spec in args[1:]:
        key = next((k for k in sols if k in Path(path_of(spec)).name), None)
        if key is None:
            print(f"{spec}: no reference solution", file=sys.stderr)
            continue
        pages.append((key, spec))
    keys = [k for k, _ in pages]
    results = []
    for i, (key, spec) in enumerate(pages):
        ref_key = keys[(i + 1) % len(keys)] if control else key
        sks = load(spec)
        refs = lp.page_labels([sk.data["decl"] for sk in sks])
        real_run = subprocess.run
        subprocess.run = no_llm      # the page itself must come from the cache
        try:
            shown, folded = page_view(sks, refs)
        finally:
            subprocess.run = real_run
        r = judge(sols[ref_key], shown, folded, DEFAULT_JUDGE)
        if r is None:
            print(f"{key}: no answer")
            continue
        counts = {}
        for k in r.get("key_ideas", []):
            counts[k.get("on_page")] = counts.get(k.get("on_page"), 0) + 1
        results.append({"page": key, "reference": ref_key, **r})
        print(f"{key:8} ref={ref_key:8} explains={r.get('explains')} route={r.get('route')} ideas={counts} "
              f"errors={len(r.get('errors', []))}")
    tot = {}
    for r in results:
        for k in r.get("key_ideas", []):
            tot[k.get("on_page")] = tot.get(k.get("on_page"), 0) + 1
    ex = [r["explains"] for r in results if isinstance(r.get("explains"), (int, float))]
    print(f"\n{len(results)} pages{' (control: wrong reference)' if control else ''}; key ideas: {tot}; "
          f"explains: mean {sum(ex) / max(len(ex), 1):.1f}, {sorted(ex)}")
    if out:
        out.write_text(json.dumps(results, ensure_ascii=False, indent=1), encoding="utf-8")


def path_of(spec):
    drive = spec[:2] if re.match(r"^[A-Za-z]:[\\/]", spec) else ""
    return drive + spec[len(drive):].partition(":")[0]


def no_llm(*a, **k):
    raise RuntimeError("not cached: run leanpaper.py on this page first")


if __name__ == "__main__":
    main(sys.argv[1:])
