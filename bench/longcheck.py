"""The test of agentcheck.py on one long paper, where reading all of the Lean source is costly.

    python bench/longcheck.py PROOFS.json PAPER.tex [--about "..."] [--plants 8] [--sheets 4] [--out R.json]

The paper must have been written by paper.py from PROOFS.json, with its PAPER.agent.json. For a
long proof the agent file leaves the source out, so here "paper+agent" is much shorter than
"paper+lean". Errors are planted one at a time, spread over the sections; the referees of paper.py
read the same damaged papers. Three more readers per kind of material get the sound paper.
"""
import argparse
import concurrent.futures as cf
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "bench")]
import agentcheck as ac  # noqa: E402
import leanpaper as lp  # noqa: E402
import paper as pp  # noqa: E402
from papercheck import KINDS, PLANT, hits, parse_plant  # noqa: E402

FINDERS = ("paper", "paper+lean", "paper+agent")
SITTERS = ("paper", "lean", "paper+lean", "paper+agent")


def read_paper(tex, agent):
    body = tex.split("\\end{abstract}\n\n", 1)[1].split("\n\n\\appendix\n", 1)[0]
    rows = [f"{r['label']} | " + ", ".join(x["declaration"] + (f"/{x['have']}" if x["have"] else "") for x in r["lean"])
            for r in agent["results"] if r["lean"]]
    return {"title": agent["title"], "abstract": agent["abstract"], "body": body, "map": "\n".join(rows)}


def parse_find(o):
    r = lp.last_json(o, ("error",))
    return r if r and isinstance(r.get("error"), bool) else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("json", type=Path)
    ap.add_argument("tex", type=Path)
    ap.add_argument("--about")
    ap.add_argument("--plants", type=int, default=8)
    ap.add_argument("--sheets", type=int, default=4)
    ap.add_argument("--reader", default=ac.READER)
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    sks = [lp.Skeleton(d, d["_source"].encode("utf-8")) for d in json.loads(a.json.read_text(encoding="utf-8"))]
    d = read_paper(a.tex.read_text(encoding="utf-8"), json.loads(a.tex.with_suffix(".agent.json").read_text(encoding="utf-8")))
    parts = [p for p in re.split(r"(?=\\section\{)", d["body"]) if p.strip()]
    source = pp.source_text(sks, a.about)

    def ask_find(e, agent, kind, what, salt=""):
        prompt = ac.FIND % ac.WITH_SHORT[kind] + ac.material(kind, e, sks, agent) + salt
        return {"kind": kind, "chars": len(prompt), "answer": pp.ask(prompt, a.reader, what, ac.unescape(parse_find))}

    def damaged(i):
        part = parts[i % len(parts)]
        kind = list(KINDS)[1 + i % 2]       # computation or reason: the statement is short and stands in every section
        title = part.split("\n", 1)[0]
        prompt = PLANT % KINDS[kind] + f"Plant it in the part that begins with {title} (attempt {i + 1}).\n\n" + d["body"]
        plant = pp.ask(prompt, pp.DEFAULT_WRITER, f"plant error {i + 1}", parse_plant(d["body"]))
        if plant is None:
            return {"plant": None}
        e = {**d, "body": d["body"].replace(plant["find"], plant["replace"])}
        agent = ac.companion(e, sks)
        rs = [ask_find(e, agent, k, f"look for error {i + 1} ({k})") for k in FINDERS]
        for r in rs:
            r["right"] = bool(r["answer"] and r["answer"]["error"]
                              and hits(r["answer"] | {"problem": str(r["answer"].get("problem", ""))}, plant))
        ref = pp.referee(e, source, pp.DEFAULT_REFEREE)
        caught = {w: any(hits(x, plant) for x in ref if x["by"] == w and x.get("must_fix")) for w in
                  ("comparison with Lean", "cold reading")} if ref is not None else None
        return {"kind": kind, "section": title, "plant": plant, "readers": rs, "referees": caught, "issues": ref}

    whole = ac.companion(d, sks)

    def sound(i):
        return [ask_find(d, whole, k, f"read the sound paper ({k})", f"\n(Reader {i + 1}.)") for k in FINDERS]

    def sheet(i):
        both = ac.material("paper+lean", d, sks, None)
        title = parts[i * len(parts) // a.sheets].split("\n", 1)[0]
        qs = pp.ask(ac.EXAM + f"\nThis is sheet {i + 1}: take the \"proof\" and \"formal\" questions from the part of the paper that "
                    f"begins with {title}.\n" + both, pp.DEFAULT_WRITER, f"write exam sheet {i + 1}", ac.unescape(ac.parse_sheet))
        if qs is None:
            return None
        text = ac.questions_text(qs)
        good = ac.parse_answers(len(qs))
        key = pp.ask(ac.SIT + both + text, pp.DEFAULT_WRITER, f"check exam sheet {i + 1}", good)
        res = {}
        for k in SITTERS:
            prompt = ac.SIT + ac.material(k, d, sks, whole) + text
            res[k] = {"chars": len(prompt), "answers": pp.ask(prompt, a.reader, f"sit exam sheet {i + 1} ({k})", good)}
        return {"questions": qs, "check": key, "readers": res}

    with cf.ThreadPoolExecutor(4) as ex:
        ds = [ex.submit(damaged, i) for i in range(a.plants)]
        ss = [ex.submit(sound, i) for i in range(3)]
        es = [ex.submit(sheet, i) for i in range(a.sheets)]
        out = {"damaged": [f.result() for f in ds], "sound": [f.result() for f in ss], "exam": [f.result() for f in es]}
    if a.out:
        a.out.write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    ds = [x for x in out["damaged"] if x["plant"]]
    for j, k in enumerate(FINDERS):
        bad = [s[j]["answer"] for s in out["sound"]]
        print(f"find  {k:12} error located {sum(x['readers'][j]['right'] for x in ds)}/{len(ds)}, sound paper accepted "
              f"{sum(bool(b) and not b['error'] for b in bad)}/{len(bad)}   (prompt {ds[0]['readers'][j]['chars'] if ds else 0} characters)")
    judged = [x["referees"] for x in ds if x["referees"]]
    for w in ("comparison with Lean", "cold reading"):
        print(f"referee, {w}: caught {sum(j[w] for j in judged)}/{len(judged)}")
    es = [e for e in out["exam"] if e and e["check"]]
    for k in SITTERS:
        cells = []
        for t in ac.TOPICS:
            v = [e["readers"][k]["answers"][i] == q["answer"] for e in es if e["readers"][k]["answers"]
                 for i, q in enumerate(e["questions"]) if q["topic"] == t and q["answer"] == e["check"][i]]
            cells.append(f"{t} {sum(v)}/{len(v)}")
        print(f"exam  {k:12} {', '.join(cells)}   (prompt {es[0]['readers'][k]['chars'] if es else 0} characters)")


if __name__ == "__main__":
    main()
