"""Does the paper, or its agent file, help an AI agent do work on the proof? Lean decides.

    python bench/taskcheck.py --baseline --check "ssh vm bash check.sh {project}"   # are the tasks sound?
    python bench/taskcheck.py --check "..." [--tasks a,b] [--rounds 2] [--out R.json]

Three kinds of task, on the two long proofs in bench/long:
- repair: the proof of a lemma is gone (in some tasks a helper used only there is gone too); write a new one;
- rebuild: the lemma is gone together with every lemma of its file that only serves it;
- extend: prove a new statement at the end of the development.
The agent answers with a Lean proof. If Lean rejects it, the agent sees the errors and may try again.
Three kinds of material: the Lean source; the paper and the source; the paper and its agent file, which
has every statement but no source. `--check` is a command that reads a Lean file on stdin, elaborates it
inside the built project and prints Lean's messages (bench/tasks/check.sh).
"""
import argparse
import concurrent.futures as cf
import copy
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "bench")]
import agentfile  # noqa: E402
import paper as pp  # noqa: E402
from longcheck import read_paper  # noqa: E402

KINDS = ("lean", "paper+lean", "paper+agent")
WORKER = ('claude -p --model sonnet --strict-mcp-config --tools "" --setting-sources "" '
          '--system-prompt "You are an expert in Lean 4 and Mathlib. You write proofs that compile."')
P, U = "PrimitiveSetsAboveX", "Erdos"
TASKS = {  # name: project, target, helpers removed with it
    "mertens": ("erdos1196", f"{P}.mertensEstimate", []),
    "firstEntry": ("erdos1196", f"{P}.firstEntryTailApproximation", [f"{P}.abs_inv_log_entryThreshold_sub_inv_log_le"]),
    "normalization": ("erdos1196", f"{P}.normalizationEstimate", []),
    "initialMass": ("erdos1196", f"{P}.tsum_initialMass_eq_one", []),
    "inertia": ("unitdistance", f"{U}.Kf_inertia_eq_bot", [f"{U}.inertia_fixes_gen"]),
    "separation": ("unitdistance", f"{U}.mink_sep_aux", []),
    "geometric": ("unitdistance", f"{U}.geometric_core", []),
    "descent": ("unitdistance", f"{U}.descent_unit", []),
    "R-mertens": ("erdos1196", f"{P}.mertensEstimate", "all"),
    "R-discriminant": ("unitdistance", f"{U}.Kf_discr_le", "all"),
    "R-geometric": ("unitdistance", f"{U}.geometric_core", "all"),
    "R-ideals": ("unitdistance", f"{U}.exists_ideal_family", "all"),
    "epsilon": ("erdos1196", "epsilon.lean", []),
    "factor": ("unitdistance", "factor.lean", []),
}
ASK = r"""You maintain a Lean 4 development. %s

THE TASK. The last declaration of the file %s below needs a proof. It will be checked by Lean, with the Mathlib version the development uses. The proof may use Mathlib, everything the file imports, and what stands before the declaration in the same file; private declarations of other files are out of reach. You cannot run Lean, so prefer steps you are sure of, and state intermediate facts with `have`.
Do not use sorry, axioms or native_decide. Do not change the statement or add other declarations.

THE BEGINNING OF THE FILE (its imports, open namespaces and variables):
%s

THE DECLARATION TO PROVE:
%s := by
  ...

Answer with one code block that starts with ```lean and contains only the proof: what replaces "by ...", starting with the word `by` at the left margin and its tactics indented by two spaces.

"""
WHAT = {"repair": "The proof of one of its results has been lost and has to be written again. Lemmas that were used only there may be lost too.",
        "extend": "A new result is to be added at its end."}
RETRY = "\n\nYOUR PREVIOUS ANSWER:\n```lean\n%s\n```\nLEAN'S MESSAGES (line 1 is the first line of your answer):\n%s\n\nCorrect the proof and answer in the same format with the whole proof."
BANNED = re.compile(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|run_cmd|ofReduceBool)\b|debug\.|skipKernelTC|#")


def split_decl(d):
    """Statement (without doc comment and `:= by`) and the byte range of a declaration."""
    src = d["_source"].encode()
    head = src[d["start"]:d["steps"][0]["start"]].decode()
    head = re.sub(r"/--.*?-/\s*", "", head, count=1, flags=re.S)
    return re.sub(r":=\s*(?:by\s*)?$", "", head).rstrip(), d["start"], d["end"]


def serving_only(ds, target):
    """The theorems of the target's file that the main theorem needs only for the target."""
    decls = agentfile.declarations(ds[-1])
    known = {d["name"]: d["uses"] for d in decls}
    defs = [d["name"] for d in decls if d["kind"] != "theorem"]     # these stay, with what they need
    by = {d["decl"]: d for d in ds}

    def reach(skip):
        seen, todo = set(), [ds[-1]["decl"], *defs, *keep]
        while todo:
            x = todo.pop()
            if x not in seen and x != skip and x in known:
                seen.add(x)
                todo += known[x]
        return seen
    keep = set()
    while True:     # lemmas nothing uses are not in the record, and may still need one of these
        gone = sorted(x for x in reach(None) - reach(target) - {target} if x in by and by[x]["file"] == by[target]["file"])
        src = by[target]["_source"].encode()
        for x in sorted([*gone, target], key=lambda x: -by[x]["start"]):
            src = src[:by[x]["start"]] + src[by[x]["end"]:]
        rest = pp.COMMENT.sub("", src.decode())
        used = {x for x in gone if re.search(rf"(?<![\w'.]){re.escape(x.split('.')[-1])}(?![\w'])", rest)}
        if not used:
            return gone
        keep |= used


def load(name):
    project, target, gone = TASKS[name]
    ds = json.loads((ROOT / f"bench/long/{project}.json").read_text(encoding="utf-8"))
    by = {d["decl"]: d for d in ds}
    if gone == "all":
        gone = serving_only(ds, target)
    if target.endswith(".lean"):    # the new statement and a proof of it, separated by ":= by"
        text = (ROOT / "bench/tasks" / target).read_text(encoding="utf-8")
        head, _, proof = text.partition(":= by\n")
        main = ds[-1]
        prefix = main["_source"].encode()[:main["end"]].decode() + "\n\n"
        return {"kind": "extend", "project": project, "file": main["file"], "prefix": prefix, "head": head.strip(),
                "proof": "by\n" + proof.rstrip(), "ds": ds, "target": re.search(r"theorem (\S+)", head).group(1),
                "gone": [], "whole": prefix}
    d = by[target]
    head, start, end = split_decl(d)
    src = d["_source"].encode()
    whole = src[:start].decode()
    cut = sorted([(by[g]["start"], by[g]["end"]) for g in gone], reverse=True)
    assert all(by[g]["file"] == d["file"] for g in gone)
    prefix = src[:start]
    for a, b in cut:
        prefix = prefix[:a] + prefix[b:]
    return {"kind": "repair", "project": project, "file": d["file"], "prefix": prefix.decode(), "head": head, "ds": ds,
            "whole": whole, "proof": "by\n  " + src[d["steps"][0]["start"]:end].decode(), "target": target, "gone": gone, "cut": cut,
            "start": start, "end": end}


def lean(t, proof, cmd, whole=False):
    """(accepted, messages) for a proof of the target; line numbers in the messages count from the proof."""
    if BANNED.search(proof):
        return False, "not allowed: " + BANNED.search(proof).group(0)
    if re.search(r"^(?:@\[|(?:private |public |protected )*(?:theorem|lemma|def|instance|end|namespace|section|open|macro|syntax|notation|"
                 r"elab|abbrev|structure|local|attribute|set_option)\b)", proof, re.M):
        return False, "the answer contains another declaration or command"
    before = (t["whole"] if whole else t["prefix"]) + t["head"] + " :=\n"
    text = before + proof.rstrip() + f"\n\n#print axioms {t['target']}\n"
    p = subprocess.run(cmd.format(project=t["project"]), input=text.encode(), capture_output=True, shell=True, timeout=1500)
    first, last, out = before.count("\n"), text.count("\n"), []
    for m in re.split(r"^(?=\S*:\d+:\d+: )", p.stdout.decode("utf-8", "replace"), flags=re.M):
        k = re.match(r"\S*?:(\d+):(\d+): (\w+)", m)
        if k and int(k.group(1)) > first and k.group(3) == "error":
            out.append(f"{int(k.group(1)) - first}:{k.group(2)}: " + m.split(": ", 1)[1].strip()[:1500])
        elif k and k.group(3) == "error":
            out.append("the statement or what precedes it: " + m.strip()[:500])
    said = re.search(r"depends on axioms: \[([^\]]*)\]", p.stdout.decode("utf-8", "replace"))
    axioms = {x.strip() for x in said.group(1).split(",")} if said else None
    if "CHECK_DONE" not in p.stdout.decode("utf-8", "replace"):
        raise RuntimeError(f"the check did not run: {(p.stdout + p.stderr)[-800:]!r}")
    if not out and (axioms is None or not axioms <= agentfile.STANDARD):
        out.append(f"axioms: {axioms}")
    return not out, "\n".join(out)[:6000]


def material(t, kind):
    ds, names = t["ds"], [t["target"], *t["gone"]]
    tex = ROOT / f"bench/long/{t['project']}.tex"
    agent = json.loads(tex.with_suffix(".agent.json").read_text(encoding="utf-8"))
    out = ""
    if "paper" in kind:
        out += "A PAPER WRITTEN FROM THE DEVELOPMENT:\n" + pp.paper_text(read_paper(tex.read_text(encoding="utf-8"), agent)) + "\n\n"
    if "lean" in kind:
        for f, s in {d["file"]: d["_source"] for d in ds}.items():
            if f == t["file"] and t["kind"] == "repair":
                rest = s.encode()[t["end"]:].decode()
                s = t["prefix"] + t["head"] + " := by\n  sorry   -- TO BE PROVED\n" + rest
            out += f"FILE {f}:\n{s}\n\n"
    if "agent" in kind:
        a = copy.deepcopy(agent)
        if t["kind"] == "repair":     # what is lost in the source is lost here too
            src = t["ds"][[d["decl"] for d in ds].index(t["target"])]["_source"].encode()
            lost = [(src[:a_].count(b"\n") + 1, src[:b_].count(b"\n") + 1) for a_, b_ in [(t["start"], t["end"]), *t["cut"]]]
            for s in a["steps"]:
                if s["lean_file"] == t["file"] and any(x <= s["lean_lines"][1] and s["lean_lines"][0] <= y for x, y in lost):
                    s["lean_quote"] = s["lean_lines"] = s["lean_file"] = None
            short = [n.removeprefix((a["namespace"] or "") + ".") for n in names]
            a["lean_declarations"] = [{k: v for k, v in x.items() if k != "uses" or x["name"] != short[0]}
                                      for x in a["lean_declarations"] if x["name"] not in short[1:]]
            for x in a["lean_declarations"]:
                if "uses" in x:
                    x["uses"] = [u for u in x["uses"] if u not in short[1:]]
        out += "THE COMPANION FILE OF THE PAPER (every Lean statement, not the source):\n" + agentfile.dump(a) + "\n\n"
    for g in t["gone"]:
        assert not re.search(rf"(?:theorem|lemma) (?:\S+\.)?{re.escape(g.split('.')[-1])}(?![\w'])", out), f"{g} is still visible"
    return out


def preamble(t):
    keep = [x for x in re.sub(r"/-.*?-/", "", t["prefix"], flags=re.S).split("\n")
            if re.match(r"(?:module$|(?:public |private |meta )*import |open |namespace |variable|universe|(?:local |scoped )*notation|"
                        r"(?:@\[expose\] )?(?:public |noncomputable )*section|end |set_option .*(?<! in)$)", x)]
    return "\n".join(keep)


def parse(o):
    m = re.findall(r"```lean[4]?\s*\n(.*?)```", o, re.S)
    if not m:
        return None
    s = m[-1].rstrip()
    s = re.sub(r"^\s*(?:theorem|lemma)\b.*?:=\s*(?=by\b)", "", s, count=1, flags=re.S)   # the statement repeated
    return s.strip("\n") if s.lstrip().startswith("by") else "by\n" + s


def attempt(name, kind, a, checks):
    t = load(name)
    base = ASK % (WHAT[t["kind"]], t["file"], preamble(t), t["head"]) + material(t, kind)
    tries, prompt = [], base
    for r in range(a.rounds):
        proof = pp.ask(prompt, a.worker, f"{name} ({kind}), attempt {r + 1}", parse)
        if proof is None:
            tries.append({"proof": None})
            break
        ok, said = checks.submit(lean, t, proof, a.check).result()
        tries.append({"proof": proof, "ok": ok, "messages": said})
        print(f"{name:14} {kind:12} attempt {r + 1}: {'accepted' if ok else 'rejected: ' + said[:110].replace(chr(10), ' ')}", flush=True)
        if ok:
            break
        prompt = base + RETRY % (proof, said)
    return {"task": name, "kind": kind, "chars": len(base), "tries": tries}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", required=True)
    ap.add_argument("--baseline", action="store_true")
    ap.add_argument("--tasks", default=",".join(TASKS))
    ap.add_argument("--kinds", default=",".join(KINDS))
    ap.add_argument("--rounds", type=int, default=2)
    ap.add_argument("--worker", default=WORKER)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    names, kinds = a.tasks.split(","), a.kinds.split(",")
    checks = cf.ThreadPoolExecutor(3)   # Lean processes at the same time
    if a.baseline:      # the original proof passes, and an empty one does not
        def one(n):
            t = load(n)
            return n, t, lean(t, t["proof"], a.check, whole=True), lean(t, "by\n  skip", a.check)
        for n, t, good, bad in checks.map(one, names):
            fine = good[0] and not bad[0] and "precedes" not in bad[1]
            print(f"{'ok ' if fine else 'BAD'} {n}: original {'accepted' if good[0] else good[1][:600]}; empty proof: {bad[1][:150]!r}; "
                  f"material {[len(material(t, k)) for k in KINDS]}", flush=True)
        return
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        out = list(ex.map(lambda x: attempt(*x, a, checks), [(n, k) for n in names for k in kinds]))
    if a.out:
        a.out.write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    for k in kinds:
        rs = [r for r in out if r["kind"] == k]
        first = sum(bool(r["tries"][0].get("ok")) for r in rs)
        done = sum(bool(r["tries"][-1].get("ok")) for r in rs)
        none = sum(any(x["proof"] is None for x in r["tries"]) for r in rs)
        print(f"{k:12} solved at once {first}/{len(rs)}, within {a.rounds} attempts {done}/{len(rs)}, no answer {none}, "
              f"mean material {sum(r['chars'] for r in rs) // len(rs)} characters")


if __name__ == "__main__":
    main()
