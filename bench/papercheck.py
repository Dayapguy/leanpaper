"""Do the referees of paper.py catch a wrong paper? Plant one error in each finished paper.

    python bench/papercheck.py NAME [NAME ...] [--out R.json]      (names as in bench/papers.sh, run first)

A saboteur LLM changes one passage so that the mathematics becomes wrong but still looks
plausible. Both referees then read the paper without being told. A plant counts as caught by
a referee when one of its must-fix objections quotes or names the changed passage; the
objections are printed, so check the matches by eye.
"""
import concurrent.futures as cf
import json
import re
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import leanpaper as lp  # noqa: E402
import paper as pp  # noqa: E402

KINDS = {
    "statement": "change the main theorem so that it no longer says what was proved (drop or weaken a hypothesis, "
                 "change strictness, a constant or a quantifier), leaving the rest of the paper alone",
    "computation": "make one computation, constant, exponent, sign or inequality direction in the proof wrong",
    "reason": "replace the reason for one key step by a plausible but invalid one, or remove a case or condition the "
              "step needs",
}
PLANT = """Below is a correct mathematics paper. To test referees, plant exactly one error: %s.
The change must make the mathematics really wrong (not merely unclear), be subtle, and not be announced in the text.
Answer with one JSON object and nothing else (escape backslashes): {"find": "<passage copied exactly from the body, occurring once>", "replace": "<the passage with the error>", "why": "<why it is wrong now>"}

"""


def spec(name):
    if name.startswith("Putnam"):
        return ROOT / f"bench/putnam-out/{name}.json", f"Problem {name[10:]} of the {name[6:10]} Putnam competition"
    return ROOT / f"bench/goedel-v3-out/{name}.json", None


def parse_plant(body):
    def good(out):
        for t in (out, re.sub(r'\\(?!["\\/])', r"\\\\", out)):
            o = lp.last_json(t, ("find",))
            if o and body.count(o.get("find", "\0")) == 1 and o.get("replace") != o["find"]:
                return o
        return None
    return good


def squash(s):
    return re.sub(r"[\s\\${}.,]|left|right|text|displaystyle", "", s)


def hits(issue, plant):
    """The objection quotes at least 12 characters (squashed) of the changed passage."""
    a, b = squash(issue.get("where", "") + "\n" + issue["problem"]), squash(plant["replace"])
    n = min(12, len(b))
    return any(b[i:i + n] in a for i in range(len(b) - n + 1))


def run(job):
    name, kind = job
    path, about = spec(name)
    sks = [lp.Skeleton(d, d["_source"].encode("utf-8")) for d in json.loads(path.read_text(encoding="utf-8"))]
    with tempfile.TemporaryDirectory() as t:
        r = pp.write_paper(sks, Path(t) / "p.tex", about, agent=False)
    d = r["paper"]
    plant = pp.ask(PLANT % KINDS[kind] + d["body"], pp.DEFAULT_WRITER, f"plant a {kind} error in {name}", parse_plant(d["body"]))
    if plant is None:
        return {"name": name, "kind": kind, "error": "no plant"}
    bad = {**d, "body": d["body"].replace(plant["find"], plant["replace"])}
    issues = pp.referee(bad, pp.source_text(sks, about), pp.DEFAULT_REFEREE)
    if issues is None:
        return {"name": name, "kind": kind, "error": "no referee answer"}
    must = [i for i in issues if i.get("must_fix")]
    return {"name": name, "kind": kind, "plant": plant, "issues": issues,
            "lean": any(hits(i, plant) for i in must if i["by"] == "comparison with Lean"),
            "cold": any(hits(i, plant) for i in must if i["by"] == "cold reading")}


def main(args):
    out = None
    if "--out" in args:
        i = args.index("--out")
        out, args = Path(args[i + 1]), args[:i] + args[i + 2:]
    sys.stdout.reconfigure(encoding="utf-8")
    kinds = list(KINDS)
    with cf.ThreadPoolExecutor(4) as ex:
        res = list(ex.map(run, [(n, kinds[i % len(kinds)]) for i, n in enumerate(args)]))
    for r in res:
        if "error" in r:
            print(f"{r['name']} {r['kind']}: {r['error']}")
            continue
        print(f"{r['name']} {r['kind']}: with Lean {'caught' if r['lean'] else 'MISSED'}, cold {'caught' if r['cold'] else 'MISSED'}"
              f"\n   plant: {r['plant']['why'][:250]}")
        for i in r["issues"]:
            print(f"   {i['by']}{'' if i.get('must_fix') else ' (style)'}: {i['problem'][:220]}")
    ok = [r for r in res if "error" not in r]
    print(f"\n{len(ok)} plants; caught by the comparison with Lean {sum(r['lean'] for r in ok)}, by the cold reading "
          f"{sum(r['cold'] for r in ok)}, by either {sum(r['lean'] or r['cold'] for r in ok)}")
    if out:
        out.write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main(sys.argv[1:])
