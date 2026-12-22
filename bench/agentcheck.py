"""What helps an AI reader more: the paper, the Lean source, both, or the paper with its agent file?

    python bench/agentcheck.py [--out R.json] [--reader CMD] NAME ...      (after papers.sh and papercheck.py)

Two tests with a small model as reader (Haiku, one call per question sheet, no tools):

* find: the paper has the error that papercheck.py planted in it, or none (every second name). The
  reader says whether there is an error and quotes it. The agent file is rebuilt from the
  damaged paper, so it cannot leak the original.
* exam: a stronger model writes multiple-choice questions from the paper and the Lean source;
  a second, independent call answers them, and only questions with the same answer count.
"""
import argparse
import concurrent.futures as cf
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "bench")]
import agentfile  # noqa: E402
import leanpaper as lp  # noqa: E402
import paper as pp  # noqa: E402
from papercheck import hits, spec  # noqa: E402

READER = pp.DEFAULT_REFEREE.replace("--model sonnet", "--model haiku")
TOPICS = ("statement", "proof", "formal")

EXAM = r"""Below are a mathematics paper and the Lean 4 development it was written from. Write an exam that tests whether a reader who has one or both of them can use the result correctly. Six multiple-choice questions, four options each, exactly one correct:
- two of topic "statement": what the main theorem does and does not give, for instance which concrete instance or variant follows from it, or whether a hypothesis may be dropped (settle that by a counterexample or by the proof);
- two of topic "proof": how the argument works: where a hypothesis is used, which step would fail under a stated change, what a stated change would do to a constant;
- two of topic "formal": the relation to Lean: which declaration or local `have` states a given fact, or whether a given step of the argument is stated in the Lean development or is not (for instance because automation closes the goal there).
Each question must be understandable on its own: state the mathematics it is about, never "Lemma 2.1" or "the second case". The answer must be certain, not a matter of opinion. Wrong options must be plausible. Vary the position of the correct option.
Answer with one JSON object and nothing else (escape backslashes): {"questions": [{"topic": "statement|proof|formal", "question": "...", "options": ["...", "...", "...", "..."], "answer": 0}]}
"""
SIT = r"""Answer the multiple-choice questions at the end, using the material below. Think each one through; if the material does not settle a question, give your best guess.
End your answer with one JSON object: {"answers": [<index 0 to 3 of the option for each question, in order>]}
"""
FIND = r"""Below is a mathematics paper%s. It may contain one mathematical error (a false statement, a wrong computation, an invalid reason), or none. Check it, using everything you are given.
End your answer with one JSON object (escape backslashes): {"error": true|false, "where": "<the wrong passage, copied from the paper, or empty>", "problem": "<what is wrong, or empty>"}
"""
WITH = {"paper": "", "lean": "", "paper+lean": ", and the Lean 4 development it was written from, which Lean has checked",
        "paper+agent": ", and a companion file for programs, which contains the Lean development it was written from (checked by Lean)"}
WITH_SHORT = {**WITH, "paper+agent": ", and a companion file for programs, which says how each step relates to the Lean 4 proof it "
                                     "was written from (checked by Lean)"}   # for long proofs, whose source is left out


def unescape(parse):
    return lambda out: parse(out) or parse(re.sub(r'\\(?!["\\/])', r"\\\\", out))


def parse_sheet(o):
    r = lp.last_json(o, ("questions",))
    ok = r and [q for q in r["questions"] if q.get("topic") in TOPICS and len(q.get("options", [])) == 4 and q.get("answer") in range(4)]
    return ok if ok and len(ok) >= 5 else None


def parse_answers(n):
    def good(o):
        r = lp.last_json(o, ("answers",))
        return r["answers"] if r and len(r["answers"]) == n and all(x in range(4) for x in r["answers"]) else None
    return good


def questions_text(qs):
    return "\nQUESTIONS:\n" + json.dumps([{"question": q["question"], "options": q["options"]} for q in qs], ensure_ascii=False, indent=1)


def material(kind, d, sks, agent):
    src = "\n\n".join(dict.fromkeys(sk.data["_source"] for sk in sks))
    out = ""
    if "paper" in kind:
        out += "\nTHE PAPER:\n" + pp.paper_text(d) + "\n"
    if "lean" in kind:
        out += "\nTHE LEAN DEVELOPMENT:\n" + src + "\n"
    if "agent" in kind:
        out += "\nTHE COMPANION FILE:\n" + agentfile.dump(agent) + "\n"
    return out


def load(name):
    path, about = spec(name)
    sks = [lp.Skeleton(d, d["_source"].encode("utf-8")) for d in json.loads(path.read_text(encoding="utf-8"))]
    old = json.loads((ROOT / f"bench/papers/{name}.agent.json").read_text(encoding="utf-8"))
    tex = (ROOT / f"bench/papers/{name}.tex").read_text(encoding="utf-8")
    body = tex.split("\\end{abstract}\n\n", 1)[1].split("\n\n\\appendix\n", 1)[0]
    rows = [f"{r['label']} | " + ", ".join(x["declaration"] + (f"/{x['have']}" if x["have"] else "") for x in r["lean"])
            for r in old["results"] if r["lean"]]
    return {"title": old["title"], "abstract": old["abstract"], "body": body, "map": "\n".join(rows)}, sks


def companion(d, sks):
    return agentfile.build(d, sks, pp.ask, pp.DEFAULT_REFEREE, {"kind": "none"}, statement=pp.signature_text(sks))


def find(name, i, reader, plant):
    d, sks = load(name)
    out = []

    def parse(o):
        r = lp.last_json(o, ("error",))
        return r if r and isinstance(r.get("error"), bool) else None
    for damaged in ((True, False) if i % 2 == 0 else (True,)):
        e = d
        if damaged:
            assert d["body"].count(plant["find"]) == 1, f"{name}: the plant no longer fits the paper"
            e = {**d, "body": d["body"].replace(plant["find"], plant["replace"])}
        agent = companion(e, sks)
        for kind in ("paper", "paper+lean", "paper+agent"):
            prompt = FIND % WITH[kind] + material(kind, e, sks, agent)
            r = pp.ask(prompt, reader, f"look for an error in {name} ({kind})", unescape(parse))
            out.append({"name": name, "damaged": damaged, "kind": kind, "chars": len(prompt), "answer": r,
                        "right": None if r is None else
                        (r["error"] and hits(r | {"problem": str(r.get("problem", ""))}, plant)) if damaged else not r["error"]})
    return out


def exam(name, reader):
    d, sks = load(name)
    both = material("paper+lean", d, sks, None)

    qs = pp.ask(EXAM + both, pp.DEFAULT_WRITER, f"write the exam for {name}", unescape(parse_sheet))
    if qs is None:
        return {"name": name, "error": "no exam"}

    text, answers = questions_text(qs), parse_answers(len(qs))
    key = pp.ask(SIT + both + text, pp.DEFAULT_WRITER, f"check the exam for {name}", answers)
    if key is None:
        return {"name": name, "error": "no check"}
    agent, res = companion(d, sks), {}
    for kind in ("paper", "lean", "paper+lean", "paper+agent"):
        prompt = SIT + material(kind, d, sks, agent) + text
        res[kind] = {"chars": len(prompt), "answers": pp.ask(prompt, reader, f"sit the exam on {name} ({kind})", answers)}
    return {"name": name, "questions": qs, "check": key, "readers": res}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("names", nargs="+")
    ap.add_argument("--reader", default=READER)
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    plants = {r["name"]: r["plant"] for r in json.loads((ROOT / "bench/papers/papercheck.json").read_text(encoding="utf-8")) if "plant" in r}
    with cf.ThreadPoolExecutor(4) as ex:
        fs = [ex.submit(find, n, i, a.reader, plants[n]) for i, n in enumerate(a.names)]
        es = [ex.submit(exam, n, a.reader) for n in a.names]
        found, exams = [x for f in fs for x in f.result()], [e.result() for e in es]
    if a.out:
        a.out.write_text(json.dumps({"find": found, "exam": exams}, ensure_ascii=False, indent=1), encoding="utf-8")
    for kind in ("paper", "paper+lean", "paper+agent"):
        for dam in (True, False):
            r = [x for x in found if x["kind"] == kind and x["damaged"] == dam]
            print(f"find  {kind:12} {'error located' if dam else 'sound paper accepted'}: {sum(bool(x['right']) for x in r)}/{len(r)}"
                  f"   no answer: {sum(x['right'] is None for x in r)}")
    good = [e for e in exams if "error" not in e]
    print(f"exam  {sum(len(e['questions']) for e in good)} questions, both strong answers agree on "
          f"{sum(q['answer'] == k for e in good for q, k in zip(e['questions'], e['check']))}")
    for kind in ("paper", "lean", "paper+lean", "paper+agent"):
        cells = []
        for t in TOPICS:
            v = [e["readers"][kind]["answers"][i] == q["answer"] for e in good if e["readers"][kind]["answers"]
                 for i, q in enumerate(e["questions"]) if q["topic"] == t and q["answer"] == e["check"][i]]
            cells.append(f"{t} {sum(v)}/{len(v)}")
        size = sum(e["readers"][kind]["chars"] for e in good) // max(1, len(good))
        print(f"exam  {kind:12} {', '.join(cells)}   (prompt {size} characters on average)")


if __name__ == "__main__":
    main()
