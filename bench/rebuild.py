"""Rebuild the final /work/Main.lean of each Goedel-Prover-V3 agent attempt by
replaying the file writes in its bash calls (heredoc writes and cp). Writes
~/gp/GP/A<n>.lean for each attempt whose last write we can follow, plus
~/gp/attempts.json with the theorem names to render."""
import json
import re
import sys
from pathlib import Path

import pyarrow.parquet as pq

rows = pq.read_table(sys.argv[1]).to_pylist()
out_dir = Path(sys.argv[2])
out_dir.mkdir(parents=True, exist_ok=True)

HEREDOC = re.compile(
    r"cat\s+(?:>\s*(?P<f1>\S+)\s*<<-?\s*['\"]?(?P<t1>\w+)['\"]?|<<-?\s*['\"]?(?P<t2>\w+)['\"]?\s*>\s*(?P<f2>\S+))[^\n]*\n",
)
CP = re.compile(r"\bcp\s+(?:-f\s+)?(\S+)\s+(\S+)")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma)\s+([^\s:({\[]+)", re.M)


def norm(path: str, cwd: str) -> str:
    path = path.strip("'\"")
    if not path.startswith("/"):
        path = cwd.rstrip("/") + "/" + path
    return path.replace("/./", "/")


def replay(cmd: str, fs: dict) -> None:
    cwd = "/work"
    m = re.match(r"\s*cd\s+(\S+)", cmd)
    if m:
        cwd = m.group(1).strip("&;")
    events = []
    for m in HEREDOC.finditer(cmd):
        tag = m.group("t1") or m.group("t2")
        f = m.group("f1") or m.group("f2")
        body_start = m.end()
        end = re.search(r"^" + re.escape(tag) + r"\s*$", cmd[body_start:], re.M)
        if not end:
            continue
        events.append((m.start(), "write", norm(f, cwd), cmd[body_start:body_start + end.start()]))
    for m in CP.finditer(cmd):
        events.append((m.start(), "cp", norm(m.group(1), cwd), norm(m.group(2), cwd)))
    for _, kind, a, b in sorted(events):
        if kind == "write":
            fs[a] = b
        elif a in fs:
            fs[b] = fs[a]
        else:
            fs.pop(b, None)  # copied from a file we cannot see


attempts = []
for i, r in enumerate(rows):
    if r["segments"] != 1:   # compacted attempts lose earlier context
        continue
    fs: dict = {}
    for m in r["messages"]:
        for tc in m.get("tool_calls") or []:
            args = tc["function"]["arguments"]
            if isinstance(args, str):
                try:
                    args = json.loads(args)
                except ValueError:
                    continue
            replay(args.get("command", ""), fs)
    src = fs.get("/work/Main.lean")
    if not src or "sorry" in src:
        continue
    names = [m.group(2) for m in DECL.finditer(src)]
    if not names:
        continue
    # short names: the extractor resolves them against the file's declarations
    p = out_dir / f"A{i}.lean"
    p.write_text(src if src.endswith("\n") else src + "\n", encoding="utf-8")
    attempts.append({"row": i, "file": f"GP/A{i}.lean", "task": r["task_id"], "key": r["key"],
                     "kind": r["kind"], "decls": names, "lines": src.count("\n")})

json.dump(attempts, open(out_dir.parent / "attempts.json", "w"), indent=1)
print(f"{len(attempts)} attempts rebuilt from {len(rows)} rows, "
      f"{len({a['task'] for a in attempts})} distinct tasks")
for a in attempts:
    print(a["row"], a["key"][:60], a["kind"], a["lines"], "lines", len(a["decls"]), "decls")
