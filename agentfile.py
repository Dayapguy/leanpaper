"""What a paper rests on, and a companion file that lets a program check and reuse it.

`trust(data)` turns the axioms and dependencies recorded by LeanPaper.lean into a verdict.
`build(...)` makes PAPER.agent.json: every numbered result with its Lean counterpart, the
steps of the proofs with the Lean text behind them, the axioms, the versions and the Lean
source. One LLM call proposes the links between steps and Lean; this script keeps a link
only if both quotes really occur, and says in the file what was and was not checked.
"""
from __future__ import annotations

import concurrent.futures as cf
import hashlib
import json
import re

import leanpaper as lp

EMBED_CAP = 60_000     # characters of Lean source up to which the file carries the source itself
SECTION_CAP = 25_000   # length of a paper from which its sections are linked separately

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
COMPILED = re.compile(r"\._native\.|^Lean\.(?:ofReduceBool|ofReduceNat|trustCompiler)$")
FORMAT = "leanpaper-agent/1"

HOW_TO_READ = (
    "This file accompanies a mathematics paper written by a language model from a Lean 4 proof. "
    "Checked by Lean: the formal statements and proofs in the files of `lean_files` (included in `lean_source` when short), as far as `trust` says. Not checked by Lean: "
    "the LaTeX statements, the prose, and that they mean the same as the formal statements. "
    "`results` are the numbered results in order; `lean` lists the declarations (and local `have`s) named by the writer. "
    "`steps` are claims inside the proofs, with a `basis`: `lean` = Lean states and proves this claim at `lean_lines`; "
    "`writer` = the claim is the writer's own reasoning or computation, which Lean never saw in this form, so check it "
    "first; `cited` = a standard theorem used without proof. The script verified that `quote` occurs in the paper and "
    "`lean_quote` in the source; a language model judged that they correspond. In `lean_declarations` the prefix `namespace` is left out of all names; "
    "those marked `external` come from another package (see `trust.packages`), and what they use in turn is not listed. To reuse the result, use "
    "`main_theorem.lean_statement`, not the LaTeX.")

LINK = r"""Below are a mathematics paper and the Lean 4 development it was written from. Lean has checked the development; nobody has checked the paper. Connect them, so that a reader can check one step without rereading everything.

List the mathematical steps of the paper's proofs in order: every claim, displayed formula, case, computation or citation that the argument depends on. Skip motivation, notation and remarks. For each step give:
- "quote": a passage of the paper that identifies the step, copied character for character from the LaTeX, 15 to 200 characters, occurring only once in the paper;
- "claim": the claim in one short self-contained sentence;
- "basis":
  "lean" if the Lean development states this claim, up to notation and trivial rearrangement, and proves it;
  "writer" if it does not: the paper derives it itself, for instance an identity where Lean only calls nlinarith, field_simp or decide, or a bound Lean obtains in another way;
  "cited" if the paper uses a standard theorem without proof;
- "lean_quote": for "lean", the Lean text that states the claim, copied character for character from the source without the line number, one line or a part of one line. For "writer" and "cited", the line of the Lean proof that does the corresponding work, or "" if there is none;
- "lean_line": the number of that line (the source is shown with line numbers), or null.

Be strict about "lean": if Lean does not state the claim, or states something weaker or different, it is "writer".

Answer with one JSON object and nothing else (escape backslashes, so \frac is written \\frac):
{"steps": [{"quote": "...", "claim": "...", "basis": "lean|writer|cited", "lean_quote": "...", "lean_line": 12}]}
"""

# ------------------------------------------------------------------- trust


def declarations(data: dict) -> list:
    """The declarations outside the standard libraries that the proof uses, as the source names them.

    Generated constants (`foo._proof_1`, constructors, recursors) are folded into the declarations using them."""
    raw = (data.get("trust") or {}).get("decls") or []
    by = {d["id"]: d for d in raw}

    def visible(d):
        return d["line"] is not None and d["kind"] not in ("constructor", "recursor")

    out = []
    for d in raw:
        if not visible(d) and d is not raw[0]:
            continue
        seen, todo, uses, gap = {d["id"]}, [d], [], False
        while todo:
            x = todo.pop()
            gap = gap or x["sorry"]
            for u in x["uses"]:
                if u in seen or u not in by:
                    continue
                seen.add(u)
                if visible(by[u]):
                    uses.append(by[u]["name"])
                else:
                    todo.append(by[u])
        out.append({"name": d["name"], "kind": d["kind"], "module": d["module"] or None, "line": d["line"],
                    "end_line": d["endLine"], "statement": d["signature"], "unproved": gap, "uses": sorted(uses),
                    "external": d.get("external", False), "doc": d.get("doc", "")})
    return out


def trust(data: dict) -> dict:
    """status: proved | compiled | assumptions | incomplete | unknown."""
    t = data.get("trust")
    if not t:
        return {"status": "incomplete" if data.get("errors") else "unknown", "axioms": None, "extra_axioms": [],
                "unproved": [], "lean_errors": data.get("errors") or []}
    extra = [a for a in t["axioms"] if a not in STANDARD and a != "sorryAx"]
    compiled = [a for a in extra if COMPILED.search(a)]
    status = ("incomplete" if "sorryAx" in t["axioms"] else "assumptions" if len(extra) > len(compiled)
              else "compiled" if compiled else "proved")
    return {"status": status, "axioms": t["axioms"], "extra_axioms": extra,
            "unproved": [d["name"] for d in declarations(data) if d["unproved"]], "lean_errors": data.get("errors") or []}


def external(data: dict) -> list:
    """What the project takes from packages other than the standard libraries."""
    return [d for d in declarations(data) if d["external"]]

# ------------------------------------------------------------------- the paper's results

ENVS = "theorem|lemma|proposition|corollary|claim"
SHARED = ENVS + "|definition|remark"


def results(body: str) -> list:
    """The numbered results of the body: number, statement, proof, and the results the proof refers to."""
    out, sec, n = [], 0, 0
    for m in re.finditer(rf"\\section\{{|\\begin\{{({SHARED})\}}(\[[^\]]*\])?(.*?)\\end\{{\1\}}", body, re.S):
        if not m.group(1):
            sec, n = sec + 1, 0
            continue
        n += 1
        lab = re.search(r"\\label\{([^}]*)\}", m.group(3))
        if m.group(1) in ENVS.split("|") and lab:
            out.append({"label": lab.group(1), "number": f"{m.group(1).capitalize()} {sec}.{n}",
                        "latex": m.group(3).replace(lab.group(0), "").strip(), "_end": m.end()})
    labels = {r["label"] for r in out}
    proofs = [(m.start(), m.group(1) or "", m.group(2).strip())
              for m in re.finditer(r"\\begin\{proof\}(?:\[([^\]]*)\])?(.*?)\\end\{proof\}", body, re.S)]
    for r in out:
        named = [p for _, head, p in proofs if f"{{{r['label']}}}" in head]
        after = [p for at, head, p in proofs if at >= r["_end"] and not re.search(r"ref\{", head)
                 and not any(r["_end"] < q["_end"] <= at for q in out)]
        r["proof_latex"] = (named or after or [None])[0]
        r["uses"] = [x for x in dict.fromkeys(re.findall(r"ref\{([^}]*)\}", r["proof_latex"] or ""))
                     if x in labels and x != r["label"]]
    for r in out:
        del r["_end"]
    return out


def squash(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def parse_links(body: str, sources: dict, section: str | None = None):
    """Parser for the linking call: keeps steps whose quotes are real; unusable if a third are not."""
    flat, part = squash(body), squash(section or body)

    def locate(q, line):
        """File and line range of a piece of Lean text near the line named, blind to the amount of white space.

        Text found only elsewhere counts if it occurs once; a bare `ring` in the wrong place does not."""
        if not q.strip():
            return None
        pat = re.compile(r"\s+".join(map(re.escape, q.split())))
        found = [(f, s.count("\n", 0, m.start()) + 1, s.count("\n", 0, m.end()) + 1)
                 for f, s in sources.items() for m in pat.finditer(s)]
        near = [x for x in found if isinstance(line, int) and abs(x[1] - line) <= 1]
        if near:
            return min(near, key=lambda x: abs(x[1] - line))
        return found[0] if len(found) == 1 else None

    def good(out):
        obj = lp.last_json(out, ("steps",)) or lp.last_json(re.sub(r'\\(?!["\\/])', r"\\\\", out), ("steps",))
        if not obj or not isinstance(obj.get("steps"), list) or (not obj["steps"] and section is None):
            return None
        kept, bad = [], 0
        for s in obj["steps"]:
            if not isinstance(s, dict) or s.get("basis") not in ("lean", "writer", "cited"):
                bad += 1
                continue
            q, at = squash(str(s.get("quote", ""))), locate(str(s.get("lean_quote") or ""), s.get("lean_line"))
            if len(q) < 8 or flat.count(q) != 1 or q not in part or (s["basis"] == "lean" and not at):
                bad += 1
                continue
            kept.append({"quote": q, "claim": s.get("claim", ""), "basis": s["basis"],
                         "lean_quote": s["lean_quote"] if at else None, "lean_file": at[0] if at else None,
                         "lean_lines": [at[1], at[2]] if at else None})
        if bad * 3 > len(obj["steps"]):
            return None
        kept.sort(key=lambda s: flat.index(s["quote"]))
        return {"steps": kept, "dropped": bad}
    return good


def link(body: str, sources: dict, numbered: str, ask, cmd: str) -> dict | None:
    """All steps of the paper; a long paper is linked one section at a time."""
    head = LINK + "\nTHE LEAN DEVELOPMENT:\n" + numbered + "\n\nTHE PAPER:\n" + body
    parts = re.split(r"(?=\\section\{)", body)
    if len(body) <= SECTION_CAP or len(parts) < 3:
        r = ask(head, cmd, "link the steps of the paper to Lean", parse_links(body, sources))
        return r and {**r, "failed": []}
    parts = [p for p in parts if p.strip()]

    def one(p):
        title = re.match(r"\\section\{(.*)", p)
        title = title.group(1)[:80] if title else "the beginning"
        # the paper as a whole is left out: a change in one section must not touch the others
        prompt = (LINK + "\nTHE LEAN DEVELOPMENT:\n" + numbered + "\n\nONE SECTION OF THE PAPER (list the steps of this "
                  "section only):\n" + p)
        return title, ask(prompt, cmd, f"link the section {title} to Lean", parse_links(body, sources, p))
    with cf.ThreadPoolExecutor(3) as ex:
        got = list(ex.map(one, parts))
    if not any(r for _, r in got):
        return None
    return {"steps": [s for _, r in got if r for s in r["steps"]], "dropped": sum(r["dropped"] for _, r in got if r),
            "failed": [t for t, r in got if not r]}


def shorten(x: dict, space: str) -> dict:
    """A declaration for the file: nothing empty, and without the namespace `space`."""
    def cut(s):
        return re.sub(rf"(?<![\w.]){re.escape(space)}\.", "", s) if space else s
    y = {"name": cut(x["name"]), "kind": x["kind"], "module": x["module"], "lines": [x["line"], x["end_line"]],
         "statement": cut(squash(x["statement"])).removeprefix(cut(x["name"])).strip(), "uses": list(map(cut, x["uses"]))}
    return {k: v for k, v in y.items() if v} | (
        {"unproved": True} if x["unproved"] else {}) | ({"external": True, "doc": x["doc"]} if x["external"] else {})


def build(d: dict, sks: list, ask, cmd: str, referees: dict, tex: str = "",
          statement: str = "") -> dict:
    """The companion file as a dict. `d` is the paper, `ask` runs an LLM command (paper.ask)."""
    main = sks[-1].data
    sources = {}
    for sk in sks:
        sources.setdefault(sk.data.get("file") or "source.lean", sk.data.get("_source") or sk.src.decode("utf-8"))
    names = {x["name"]: x for sk in sks for x in declarations(sk.data)}   # the main theorem's record wins
    where = {}
    for line in d.get("map", "").splitlines():
        lab, _, name = line.partition("|")
        where[lab.strip().strip("`").removeprefix("\\label{").rstrip("}")] = name.strip().strip("`").replace("\\_", "_")
    res = results(d["body"])
    given = {sk.data["decl"]: sk for sk in sks}
    for r in res:
        r["lean"] = []
        for part in filter(None, (x.strip().strip("`") for x in re.split(r"[,;]", where.get(r["label"], "")))):
            decl, _, have = part.partition("/")
            sk = next((s for n, s in given.items() if n == decl or n.endswith("." + decl)), None)
            r["lean"].append({"declaration": decl, "have": have or None, "file": sk.data.get("file") if sk else None,
                              "declaration_statement": sk.data["signature"] if sk else None})
    def numbered(some):
        return "\n\n".join(f"FILE {f}\n" + "\n".join(f"{i:4}| {x}" for i, x in enumerate(s.split("\n"), 1))
                           for f, s in some.items())
    links = link(d["body"], sources, numbered(sources), ask, cmd)
    # the namespace most names share is said once
    heads = [n.rsplit(".", 1)[0] for n in names if "." in n]
    space = max(set(heads), key=heads.count) if len(heads) * 2 > len(names) else ""
    embed = sum(map(len, sources.values())) <= EMBED_CAP
    t = main.get("trust") or {}
    return {
        "format": FORMAT, "how_to_read": HOW_TO_READ, "title": d["title"], "abstract": d["abstract"],
        "tex_sha256": hashlib.sha256(tex.encode()).hexdigest() if tex else None,
        "main_theorem": {"lean_name": main["decl"], "lean_statement": main["signature"],
                         "statement_with_definitions": statement or None, "file": main.get("file"),
                         "paper_label": next((r["label"] for r in res if any(x["declaration"] == main["decl"] and not x["have"]
                                                                               for x in r["lean"])), None)},
        "trust": {**trust(main), "checked_by": "Lean elaborated the file and its kernel accepted the declarations; no "
                                               "independent kernel replay was done" if t else "not recorded",
                  "lean_version": t.get("lean"), "packages": main.get("_packages")},
        "referees": referees,
        "results": res,
        "steps": links["steps"] if links else None,
        "sections_without_steps": links["failed"] if links else None,
        "steps_dropped": links["dropped"] if links else None,
        "namespace": space or None,
        "lean_declarations": [shorten(x, space) for x in names.values()],
        "lean_files": {f: {"sha256": hashlib.sha256(s.encode()).hexdigest(), "lines": s.count("\n") + 1}
                       for f, s in sources.items()},
        "lean_source": sources if embed else None,
    }


def dump(a: dict) -> str:
    """JSON with one line per result, step and declaration: greppable, and half the size of an indented file."""
    def one(v):
        return json.dumps(v, ensure_ascii=False)
    return "{\n" + ",\n".join(f"{one(k)}: " + ("[\n" + ",\n".join(map(one, v)) + "\n]" if isinstance(v, list) and v else one(v))
                              for k, v in a.items()) + "\n}\n"
