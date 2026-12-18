"""Readability numbers for pages made with summaries (cache only, no LLM call).

    python bench/summarystats.py proofs.json[:leanaudit.json] [more ...] [--show]

Per theorem: sentences and words of the full proof, words of the proof sketch,
objections of the summary check and of the reader check, and what the fix loop did.
"""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import leanpaper as lp  # noqa: E402
from reviewcheck import load  # noqa: E402


def no_llm(*a, **k):
    raise RuntimeError("not cached")


def main(args):
    show = "--show" in args
    specs = [a for a in args if a != "--show"]
    subprocess.run = no_llm
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    tot = {"thm": 0, "summ": 0, "full": 0, "sk": 0, "obj": 0, "steps": 0, "flag": 0, "fixed": 0, "left": 0}
    print(f"{'theorem':40} {'sent':>5} {'words':>6} {'sketch':>7} {'steps':>5} {'objections':>10}")
    for spec in specs:
        sks = load(spec)
        refs = lp.page_labels([sk.data["decl"] for sk in sks])
        for sk in sks:
            try:
                stmt = lp.polish(sk, lp.DEFAULT_LLM, refs=refs)
                lp.review(sk, stmt, lp.DEFAULT_REVIEW_LLM, refs)
                flagged = sum(bool(x.review) for x in sk.all_items + sk.all_sections) + bool(sk.stmt_review)
                if flagged:
                    stmt = lp.repair(sk, stmt, lp.DEFAULT_LLM, lp.DEFAULT_REVIEW_LLM, refs)
                    tot["flag"] += flagged
                    tot["fixed"] += sum(bool(x.repaired) and not x.review for x in sk.all_items + sk.all_sections) \
                        + bool(sk.stmt_repaired and not sk.stmt_review)
                    tot["left"] += sum(bool(x.review) for x in sk.all_items + sk.all_sections) + bool(sk.stmt_review)
                    if show:
                        for x in sk.all_items + sk.all_sections:
                            if x.repaired:
                                print(f"  FIX {x.id}: {x.before_repair}\n   -> {x.text}\n   left: {x.review}")
                if lp.summarize(sk, stmt, lp.DEFAULT_LLM, refs) and \
                        lp.review_summary(sk, stmt, lp.DEFAULT_REVIEW_LLM, refs):
                    first = len(sk.summary.get("idea_review", [])) + sum(len(s.get("review", []))
                                                                         for s in sk.summary["steps"])
                    tot["obj0"] = tot.get("obj0", 0) + first
                    lp.read_summary(sk, stmt, lp.DEFAULT_REVIEW_LLM, refs)
                    reads = [o for o in sk.summary.get("idea_review", []) + [o for s in sk.summary["steps"]
                                                                            for o in s.get("review", [])]
                             if o.split(":")[0] in lp.READ_KINDS]
                    tot["read0"] = tot.get("read0", 0) + len(reads)
                    if show:
                        for o in reads:
                            print("  READER:", o)
                    if lp.repair_summary(sk, stmt, lp.DEFAULT_LLM, lp.DEFAULT_REVIEW_LLM, refs) and show:
                        print("  SUMMARY FIXED; objections were:", sk.summary["fixed_from"])
            except RuntimeError:
                print(f"{sk.data['decl'][:40]:40} (not cached)")
                continue
            words = [x.text for x in sk.all_items + sk.all_sections if x.text]
            full = sum(lp.word_count(t) for t in words)
            tot["thm"] += 1
            tot["full"] += full
            if not sk.summary:
                print(f"{sk.data['decl'][:40]:40} {len(words):5} {full:6}       -")
                continue
            sm = sk.summary
            skw = lp.word_count(sm["idea"]) + sum(lp.word_count(s["text"]) for s in sm["steps"])
            obj = len(sm.get("idea_review", [])) + sum(len(s.get("review", [])) for s in sm["steps"])
            tot["summ"] += 1
            tot["sk"] += skw
            tot["obj"] += obj
            tot["steps"] += len(sm["steps"]) + 1
            print(f"{sk.data['decl'][:40]:40} {len(words):5} {full:6} {skw:7} {len(sm['steps']):5} {obj:10}")
            if show:
                print("  IDEA:", sm["idea"], sm.get("idea_review", ""))
                for i, s in enumerate(sm["steps"], 1):
                    print(f"  {i}. {s['text']}  covers={len(s['covers'])} {s.get('review', '')}")
    print(f"\n{tot['thm']} theorems; {tot['summ']} get a sketch. Their sketches total {tot['sk']} words "
          f"(full proofs of all theorems: {tot['full']}). The summary check objects {tot.get('obj0', 0)} times "
          f"in {tot['steps']} idea paragraphs and steps, the reader check {tot.get('read0', 0)} times; "
          f"after the fix loop {tot['obj']} objections remain.")
    print(f"Fix loop: {tot['flag']} objections to the wording; after one rewording the review accepts "
          f"{tot['fixed']} sentences, {tot['left']} objections remain.")


if __name__ == "__main__":
    main(sys.argv[1:])
