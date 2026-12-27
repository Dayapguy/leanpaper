#!/usr/bin/env python3
"""leanpaper: turn a Lean 4 proof into a paper proof a human can read.

    python leanpaper.py PROJECT DECL [DECL ...] [--file F.lean] [--out proof.html] [--no-llm]

Pipeline (hybrid):
 1. `LeanPaper.lean` re-elaborates the file inside the project and dumps the
    proof as a tree of tactic steps with the goal state before/after each.
 2. A deterministic skeleton is built from that tree: case splits, induction,
    claims (`have`), witnesses and closing steps become sections and template
    sentences. The structure of the paper proof is fixed here, by Lean.
 3. An LLM rewords each template sentence into mathematical English with
    LaTeX, one call per theorem. It is told to keep each sentence's content;
    it cannot add, drop or reorder steps.
 4. A deterministic check that each worded sentence keeps the symbols of its
    Lean step, and a second LLM call (a referee) that compares each sentence
    with its Lean step and lists where they disagree.
 5. The result is an HTML page: the paper proof on the left, the Lean source
    on the right; clicking a sentence shows the Lean step and its goals.
"""
from __future__ import annotations

import argparse
import difflib
import hashlib
import html
import json
import os
import re
import shlex
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXTRACTOR = HERE / "LeanPaper.lean"
CACHE_VERSION = "1"

DEFAULT_LLM = ('claude -p --model sonnet --strict-mcp-config --tools "" --setting-sources "" '
               '--system-prompt "You are a careful mathematician who writes clear textbook proofs."')

# ---------------------------------------------------------------- extraction


def find_file(project: Path, decl: str) -> Path:
    return next(iter(group_files(project, [decl], None)))


def group_files(project: Path, decls: list, file: Path | None) -> dict:
    """Search local sources once, skipping dependency trees before descent."""
    if file:
        return {project / file: list(dict.fromkeys(decls))}
    shorts = dict.fromkeys(d.split(".")[-1] for d in decls)
    patterns = {
        name: re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)*(?:theorem|lemma|def|example)\s+"
                         + r"(?:[\w.']*\.)?" + re.escape(name) + r"(?![\w'])", re.M)
        for name in shorts
    }
    hits = {name: [] for name in shorts}
    for root, dirs, files in os.walk(project):
        if Path(root) == project:
            dirs[:] = [d for d in dirs if d not in (".lake", "lake-packages")]
        for filename in files:
            if not Path(filename).match("*.lean") or filename == "lakefile.lean":
                continue
            path = Path(root) / filename
            try:
                source = path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                continue
            for name, pattern in patterns.items():
                if pattern.search(source):
                    hits[name].append(path)
    groups = {}
    for decl in dict.fromkeys(decls):
        short = decl.split(".")[-1]
        paths = sorted(hits[short])
        if not paths:
            sys.exit(f"leanpaper: no file in {project} declares {short}; pass --file")
        if len(paths) > 1:
            print(f"leanpaper: {short} found in {len(paths)} files, using {paths[0]} (pass --file to choose)",
                  file=sys.stderr)
        groups.setdefault(paths[0], []).append(decl)
    return groups


def extract(project: Path, file: Path, decls: list, use_cache: bool = True, timeout: int = 3600) -> dict:
    """Extract several declarations of one file with a single Lean run."""
    src = file.read_bytes()
    base = hashlib.sha256(b"\0".join([CACHE_VERSION.encode(), EXTRACTOR.read_bytes(), src])).hexdigest()[:16]
    cdir = project / ".lake" / "leanpaper"
    out, todo = {}, []
    for d in decls:
        c = cdir / f"{base}-{hashlib.sha256(d.encode()).hexdigest()[:8]}.json"
        if use_cache and c.exists():
            out[d] = json.loads(c.read_text(encoding="utf-8"))
        else:
            todo.append(d)
    if todo:
        rel = str(file.resolve().relative_to(project.resolve())).replace(os.sep, "/")
        cmd = ["lake", "env", "lean", "--run", str(EXTRACTOR), rel, *todo]
        print(f"leanpaper: elaborating {rel} for {len(todo)} declaration(s) ...", file=sys.stderr)
        p = subprocess.run(cmd, cwd=project, env=lean_env(project), capture_output=True, text=True, encoding="utf-8", timeout=timeout)
        lines = [l for l in p.stdout.splitlines() if l.startswith("{")]
        if not lines:
            sys.exit(f"leanpaper: extractor failed (exit {p.returncode}):\n{p.stderr[-3000:]}{p.stdout[-3000:]}")
        cdir.mkdir(parents=True, exist_ok=True)
        for l in lines:
            data = json.loads(l)
            d = data.get("decl", "")
            match = next((x for x in todo if x == d or d.endswith("." + x) or x.endswith("." + d)), d)
            out[match] = data
            if "error" not in data:
                (cdir / f"{base}-{hashlib.sha256(match.encode()).hexdigest()[:8]}.json").write_text(l, encoding="utf-8")
    return out


def external_roots(project: Path) -> list:
    """Root modules of the packages the project depends on (`Mathlib`, ...)."""
    m = project / "lake-manifest.json"
    here = [project / p["dir"] for p in json.loads(m.read_text(encoding="utf-8")).get("packages", [])
            if p.get("type") == "path"] if m.exists() else []
    dirs = [*(project / ".lake" / "packages").glob("*"), *here]
    return sorted({f.stem for d in dirs for f in d.glob("*.lean") if f.stem != "lakefile"})


def lean_env(project: Path) -> dict:
    return {**os.environ, "LEANPAPER_EXTERNAL": ",".join(external_roots(project))}


def lean_trust(project: Path, module: str, decl: str) -> dict | None:
    """What `decl` rests on, from the compiled project (None if it is not built)."""
    p = subprocess.run(["lake", "env", "lean", "--run", str(EXTRACTOR), "--trust", module, decl], cwd=project,
                       env=lean_env(project), capture_output=True, text=True, encoding="utf-8", timeout=1800)
    line = next((x for x in p.stdout.splitlines() if x.startswith("{")), None)
    if line is None:
        print(f"leanpaper: no dependency record from the compiled {module} (run `lake build`?): "
              f"{(p.stderr + p.stdout).strip()[-400:]}", file=sys.stderr)
    return json.loads(line) if line else None


def packages(project: Path) -> list:
    """Name and exact revision of every package the project depends on."""
    f = project / "lake-manifest.json"
    if not f.exists():
        return []
    return [{k: p.get(k) for k in ("name", "url", "rev", "inputRev")}
            for p in json.loads(f.read_text(encoding="utf-8")).get("packages", [])]

# ------------------------------------------------------------------ skeleton

# Steps that only arrange other steps: their children take their place.
TRANSPARENT = {"classical", "tacticClassical_", "cdot", "case", "case'", "next", "tactic_<;>_", "paren", "first", "try", "focus",
               "allGoals", "anyGoals", "repeat", "repeat'", "tacticTry_", "tacticRepeat_", "«tactic_<;>_»",
               "tacticNext_=>_", "seq_focus", "«tactic_·._»", "calcSteps", "calcFirstStep", "calcStep"}

METHOD = [  # (substring of the kind, description of what the tactic does)
    ("nlinarith", "nonlinear arithmetic"), ("linarith", "linear arithmetic"),
    ("omega", "integer arithmetic"), ("positivity", "positivity of each term"),
    ("polyrith", "a polynomial identity"), ("ring", "algebraic manipulation"),
    ("field_simp", "clearing denominators"), ("norm_num", "numerical computation"),
    ("nativedecide", "compiled computation (native_decide), which the kernel does not check"),
    ("decide", "a finite check"), ("gcongr", "monotonicity"), ("bound", "bounding each term"),
    ("aesop", "routine logical reasoning"), ("tauto", "propositional logic"), ("grind", "automated reasoning"),
    ("simp", "simplification"), ("norm_cast", "moving casts"), ("exact_mod_cast", "moving casts"),
    ("push_cast", "moving casts"), ("rfl", "definition (both sides compute to the same value)"),
    ("trivial", "a trivial argument"), ("contradiction", "contradictory hypotheses"),
    ("assumption", "a hypothesis"), ("exact?", "a library lemma"), ("apply?", "a library lemma"),
    ("linear_combination", "a linear combination of the hypotheses"),
    ("fun_prop", "routine function properties"), ("continuity", "continuity of each part"),
    ("measurability", "measurability of each part"), ("infer_instance", "a known instance"),
]


# Tactics described by what they do to the goal: (substring of the kind, verb phrase).
VERB = {
    "subst": "Substituting the equation",
    "intervalcases": "Checking each possible value",
    "pushneg": "Pushing the negation inward",
    "ext": "By extensionality",
    "congr": "Comparing both sides part by part",
    "convert": "Comparing the goal with",
    "filterupwards": "Working eventually (on a set of full measure / a neighbourhood)",
    "left": "We prove the left alternative",
    "right": "We prove the right alternative",
    "symm": "By symmetry",
    "contrapose": "Passing to the contrapositive",
    "induction": "By induction",
}


def short_kind(kind: str) -> str:
    return kind.split(".")[-1]


def kind_class(kind: str) -> str:
    k = short_kind(kind).lower()
    if "sorry" in k:
        return "sorry"
    if k in ("intro", "intros", "rintro") or k.startswith("intro"):
        return "intro"
    if k == "obtain" or k.startswith("rcases") or k in ("cases", "casesm", "cases'", "rcases"):
        return "obtain"
    if k.startswith("induction"):
        return "induction"
    if "have" in k or k.startswith("tacticlet") or k.startswith("replace") or k == "set" or k.startswith("settactic"):
        return "have"
    if "suffices" in k:
        return "suffices"
    if "bycases" in k or "by_cases" in k:
        return "by_cases"
    if "bycontra" in k or "by_contra" in k:
        return "by_contra"
    if k in ("refine", "refine'", "use", "anonymousctor", "constructor", "exists", "tacticexists_,,",
             "existsintro", "tacticuse_") or k.startswith("tacticuse") or k.startswith("tacticexists") \
            or k.startswith("usesyntax"):
        return "refine"
    if k in ("apply", "applyrules") or k.startswith("tacticapply"):
        return "apply"
    if k == "exact":
        return "exact"
    if k in ("rwseq", "rewriteseq", "tacticrw__", "rw", "erw", "rwa__") or k.startswith("tacticrw") \
            or k.startswith("rwa") or k.startswith("tacticerw"):
        return "rewrite"
    if k.startswith("conv") or k in ("convlhs", "convrhs", "convat") or "conv" == k:
        return "conv"
    if "calc" in k:
        return "calc"
    if k in ("exfalso", "tacticexfalso"):
        return "exfalso"
    if k in ("unfold", "delta", "change", "show", "dsimp", "tacticshow_") or k.startswith("tacticunfold") \
            or k.startswith("tacticshow") or k.startswith("tacticchange"):
        return "unfold"
    for sub, _ in METHOD:
        if sub.replace("_", "") in k.replace("_", ""):
            return "auto"
    for sub in VERB:
        if sub in k.replace("_", ""):
            return "verb"
    return "other"


def method_of(kind: str) -> str:
    k = short_kind(kind).lower().replace("_", "")
    for sub, desc in METHOD:
        if sub.replace("_", "") in k:
            return desc
    return f"`{short_kind(kind)}`"


def L(x: str) -> str:
    """Mark a Lean expression in a template."""
    return f"⟦{x.strip()}⟧"


def hyp_ref(h: dict) -> str:
    return f"{L(h['type'])} ({h['name']})"


@dataclass
class Item:
    id: str
    template: str
    step: dict | None
    routine: bool = False
    flags: list = field(default_factory=list)
    unused: list = field(default_factory=list)  # names of the facts never used
    sub: list = field(default_factory=list)   # nested Sections (a claim's proof, cases)
    text: str | None = None                   # LLM wording
    missing: list = field(default_factory=list)  # faithfulness check: what the wording may leave out
    variants: list = field(default_factory=list)       # folded cases: this step's template in the other cases
    variant_steps: list = field(default_factory=list)
    calc: list = field(default_factory=list)           # calc chain: [{rel, why, start, end, inline}]
    review: list = field(default_factory=list)         # the reviewing LLM's objections
    repaired: list = field(default_factory=list)       # objections that led to a rewording
    before_repair: str | None = None


@dataclass
class Section:
    id: str
    label: str
    template: str            # header sentence (may be "")
    items: list = field(default_factory=list)
    text: str | None = None
    missing: list = field(default_factory=list)
    goal_step: dict | None = None   # a step whose goals give the header's local names
    folded: list = field(default_factory=list)  # the cases this section stands for, if folded
    review: list = field(default_factory=list)
    repaired: list = field(default_factory=list)
    before_repair: str | None = None


class Skeleton:
    def __init__(self, data: dict, src: bytes):
        self.data = data
        self.src = src
        self.n = 0
        self.goal_section: dict[str, Section] = {}
        self.all_items: list[Item] = []
        self.all_sections: list[Section] = []
        self.stmt_missing: list = []
        self.stmt_review: list = []     # the reviewing LLM's objections to the worded statement
        self.stmt_repaired: list = []   # objections that led to rewording the statement
        self.stmt_before_repair: str | None = None
        self.summary: dict | None = None  # {"idea", "steps": [{"text", "covers", "review"}], "idea_review"}
        self.audit_notes: list = []     # leanaudit's notes on the statement, for the LLM
        self.root = self.section("", "")
        steps = self.flatten(data["steps"])
        self.form, body, boff = self.proof_form()
        if self.form == "by" and steps and steps[0]["before"]:
            self.goal_section[steps[0]["before"][0]["id"]] = self.root
            self.process(steps)
        elif self.form == "match":
            self.equations(body, boff, steps)
        else:
            self.term(self.root, body, boff, steps)
        self.mark_unused()
        for it in list(self.all_items):
            if it.sub:
                self.fold(it)
        self.merge_routine()
        self.reindex()
        # the old extractor read unused statement hypotheses off the first tactic
        # block, which is not the whole proof in a term-mode or pattern-matching proof
        self.unused_hyps = data.get("unusedHyps", []) if (data.get("unusedHypsFrom") == "value"
                                                           or self.form == "by") else []

    # -- helpers
    def new_id(self, p: str) -> str:
        self.n += 1
        return f"{p}{self.n}"

    def section(self, label: str, template: str) -> Section:
        s = Section(self.new_id("s"), label, template)
        self.all_sections.append(s)
        return s

    def add(self, sec: Section, item: Item) -> Item:
        sec.items.append(item)
        self.all_items.append(item)
        return item

    def text(self, step: dict) -> str:
        return self.src[step["start"]:step["end"]].decode("utf-8", "replace")

    def proof_text(self) -> str:
        return self.proof_form()[1]

    def proof_form(self) -> tuple[str, str, int]:
        """("by" | "term" | "match", the proof's text, its byte offset)."""
        full = self.src[self.data["start"]:self.data["end"]].decode("utf-8", "replace")
        i = top_level_index(full, ":=")
        m = re.search(r"\n[ \t]*\|", full)
        if m and (i < 0 or m.start() < i):
            return "match", full[m.start():], self.data["start"] + len(full[:m.start()].encode())
        if i < 0:
            return "term", full, self.data["start"]
        body = full[i + 2:]
        off = self.data["start"] + len(full[:i + 2].encode())
        return ("by" if body.lstrip().startswith("by") else "term"), body, off

    def blocks(self, kids: list) -> list:
        """Split steps into blocks, one per goal that no earlier step produced
        (the `by` blocks of a term, the alternatives of a match)."""
        out, seen = [], set(self.goal_section)
        for c in kids:
            if not c["before"]:
                continue
            gid = c["before"][0]["id"]
            if gid not in seen or not out:
                out.append([])
                seen.add(gid)
            out[-1].append(c)
            seen.update(a["id"] for a in c["after"])
        return out

    def pseudo_step(self, start: int, end: int, consts: list | None = None) -> dict:
        return {"kind": "term", "start": start, "end": end, "before": [], "after": [], "children": [],
                "consts": consts if consts is not None else self.term_consts(), "used": [], "unused": []}

    def term_consts(self) -> list:
        me = self.data.get("decl", "")
        return [c for c in self.data.get("consts", []) if c.get("type") and c["name"] != me
                and not c["name"].endswith("." + me.split(".")[-1]) and not re.fullmatch(r"Type.*|Sort.*", c["type"])]

    def conclusion(self) -> str:
        sig = self.data.get("signature", "")
        i = top_level_index(sig, " : ")
        return sig[i + 3:] if i >= 0 else sig

    def recursive(self, t: str) -> bool:
        """Does this text call the declaration being proved (a recursive proof)?"""
        me = self.data.get("decl", "").split(".")[-1]
        return bool(me) and self.form == "match" and bool(re.search(r"(?<![\w.'])" + re.escape(me) + r"(?![\w'])", t))

    def term(self, sec: Section, body: str, boff: int, kids: list) -> None:
        """A term-mode proof: one sentence for the term, with each `by` block
        inside it proved in a sub-section."""
        blocks = self.blocks(kids)
        bb = body.encode("utf-8")
        holes = []
        for blk in blocks:
            bs, be = min(c["start"] for c in blk) - boff, max(c["end"] for c in blk) - boff
            by = bb.rfind(b"by", 0, max(bs, 0))
            if 0 <= by < bs:
                holes.append((by, be))
        for by, be in sorted(holes, reverse=True):
            bb = bb[:by] + "⋯".encode() + bb[be:]
        text = bb.decode("utf-8", "replace").strip()
        it = self.add(sec, Item(self.new_id("i"), self.term_template(text, bool(blocks)), None))
        it.step = self.pseudo_step(boff, boff + len(body.encode("utf-8")))
        for blk in blocks:
            g = blk[0]["before"][0]
            sub = self.section("", f"We show {L(g['target'])}." if len(blocks) > 1 or text != "⋯" else "")
            sub.goal_step = {"before": [g], "after": []}
            it.sub.append(sub)
            self.goal_section[g["id"]] = sub
            self.process(blk)

    def term_template(self, t: str, holes: bool) -> str:
        t = t.strip()
        tail = " (⋯ marks the parts proved below)" if holes and "⋯" in t else ""
        m = re.match(r"(?:fun|λ)\s+(.+?)\s*(?:=>|↦)\s*(.*)$", t, re.S)
        if m:
            rest = self.term_template(m.group(2), holes)
            return f"Let {L(m.group(1))}. " + rest
        if t == "⋯":
            return "We prove the claim directly."
        if t.startswith("⟨") and t.endswith("⟩"):
            comps = split_top(t[1:-1], ",")
            concl = self.conclusion()
            if concl.lstrip().startswith("∃") and len(comps) >= 2:
                return f"We take {L(comps[0])}; the remaining parts are " + ", ".join(L(c) for c in comps[1:]) + tail + "."
            return "The claim is the combination of " + ", ".join(L(c) for c in comps) + tail + "."
        m = re.match(r"([\w.'@]+)\s+(.+)$", t, re.S)
        if m and not m.group(1) in ("by", "match", "if", "let", "have", "show", "calc"):
            args = split_top(m.group(2).replace("\n", " "), " ")
            return f"The claim follows from {L(m.group(1))} applied to " + ", ".join(L(x) for x in args) + f"{tail}."
        return f"The claim follows from {L(t)}{tail}."

    def equations(self, body: str, boff: int, kids: list) -> None:
        """A proof by pattern matching (`| 0 => ... | k + 1 => ...`)."""
        alts, pos = [], 0
        bstr = body
        starts = [m.start() for m in re.finditer(r"(?:^|\n)[ \t]*\|", bstr)]
        for k, st in enumerate(starts):
            en = starts[k + 1] if k + 1 < len(starts) else len(bstr)
            seg = bstr[st:en]
            bar = seg.index("|")
            arrow = top_level_index(seg, "=>")
            if arrow < 0:
                continue
            pat, rhs = seg[bar + 1:arrow].strip(), seg[arrow + 2:]
            a = boff + len(bstr[:st + arrow + 2].encode())
            b = boff + len(bstr[:en].encode())
            alts.append((pat, rhs, a, b))
        me = self.data["decl"].split(".")[-1]
        rec = [bool(re.search(r"(?<![\w.'])" + re.escape(me) + r"(?![\w'])", rhs)) for _, rhs, _, _ in alts]
        lead = f"We argue by cases on the form of the argument ({len(alts)} cases)"
        if any(rec):
            lead += "; a case may use the claim for a smaller argument (Lean checks that the recursion terminates)"
        it = self.add(self.root, Item(self.new_id("i"), lead + ".", None))
        it.step = self.pseudo_step(self.data["start"], self.data["end"])
        sig = self.data.get("signature", "")
        head = sig[:top_level_index(sig, " : ")] if top_level_index(sig, " : ") >= 0 else ""
        binders = [n for grp in re.findall(r"\(([\w'₀-₉ ]+?)\s*:", head) for n in grp.split()]
        var = binders[-1] if binders else None
        for (pat, rhs, a, b), r in zip(alts, rec):
            eq = f"{var} = {pat}" if var and top_level_index(pat, ",") < 0 else pat
            sub = self.section(f"Case {eq}", f"Case {L(eq)}" + (", using the claim for a smaller argument" if r else "") + ".")
            it.sub.append(sub)
            mine = [c for c in kids if a <= c["start"] < b]
            if rhs.lstrip().startswith("by") and mine and mine[0]["before"]:
                g = mine[0]["before"][0]
                sub.goal_step = {"before": [g], "after": []}
                self.goal_section[g["id"]] = sub
                self.process(mine)
            else:
                self.term(sub, rhs, a, mine)

    def reindex(self) -> None:
        """Recompute the item and section lists in reading order."""
        self.all_items, self.all_sections = [], []

        def walk(sec: Section):
            self.all_sections.append(sec)
            for it in sec.items:
                self.all_items.append(it)
                for s in it.sub:
                    walk(s)
        walk(self.root)

    # -- folding
    def body_sig(self, sec: Section) -> tuple:
        return tuple((self.text(x.step) if x.step and x.step.get("kind") != "term" else x.template,
                      tuple(self.body_sig(s) for s in x.sub)) for x in sec.items)

    def fold(self, it: Item) -> None:
        """Cases of one split whose proofs are the same Lean text become one
        section: "Cases n = 0, 1, 2 and 4: ..." (each case keeps its header)."""
        groups: dict = {}
        for sec in it.sub:
            if sec.items:
                groups.setdefault(self.body_sig(sec), []).append(sec)
        if all(len(g) < 2 for g in groups.values()):
            return
        out, done = [], set()
        for sec in it.sub:
            g = groups.get(self.body_sig(sec)) if sec.items else None
            if not g or len(g) < 2:
                out.append(sec)
                continue
            if id(g[0]) in done:
                continue
            done.add(id(g[0]))
            rep = g[0]
            f = self.section(fold_label([s.label for s in g]), fold_header(g))
            f.folded = g
            f.goal_step = rep.goal_step
            f.items = rep.items
            for j, x in enumerate(f.items):
                x.variants = [s.items[j].template for s in g[1:] if j < len(s.items)]
                x.variant_steps = [s.items[j].step for s in g[1:] if j < len(s.items)]
            out.append(f)
        it.sub = out

    def merge_routine(self) -> None:
        """Runs of routine steps (rewriting, unfolding, simplifying) become one sentence."""
        def walk(sec: Section):
            out, run = [], []

            def flush():
                out.extend([self.merged(run)] if len(run) >= 2 else run)
                run.clear()
            for it in sec.items:
                if it.routine and it.step and not it.sub and not it.flags and not it.variants \
                        and it.step["before"] and (not run or run[-1].step["after"][:1] and
                                                   run[-1].step["after"][0]["id"] == it.step["before"][0]["id"]):
                    run.append(it)
                else:
                    flush()
                    out.append(it)
                for s in it.sub:
                    walk(s)
            flush()
            sec.items = out
        walk(self.root)

    def merged(self, run: list) -> Item:
        first, last = run[0].step, run[-1].step
        g = first["before"][0]
        consts, seen = [], set()
        for x in run:
            for c in x.step.get("consts", []):
                if c["name"] not in seen:
                    seen.add(c["name"])
                    consts.append(c)
        step = {"kind": "merged", "start": first["start"], "end": last["end"], "before": first["before"],
                "after": last["after"], "consts": consts, "children": [], "unused": [],
                "used": sorted({u for x in run for u in x.step.get("used", [])})}
        phrases = []
        for x in run:
            p = self.phrase(x.step)
            if not phrases or phrases[-1] != p:
                phrases.append(p)
        lead = ", then ".join(phrases)
        lead = lead[0].upper() + lead[1:]
        g2 = last["after"][0] if last["after"] else None
        closes = not last["after"] or last["before"][0]["id"] not in {a["id"] for a in last["after"]} and \
            not [a for a in last["after"] if a["id"] not in {b["id"] for b in last["before"]}]
        if closes:
            t = f"{lead} proves {L(g['target'])}."
        else:
            parts = []
            if g2 and g2["target"] != g["target"]:
                parts.append(f"the goal becomes {L(g2['target'])}")
            old = {h["name"]: h["type"] for h in g["hyps"]}
            parts += [f"{L(h['name'])} becomes {L(h['type'])}" for h in (g2 or {}).get("hyps", [])
                      if h["name"] in old and old[h["name"]] != h["type"]]
            t = lead + (", " + "; ".join(parts) if parts else "") + "."
        return Item(self.new_id("i"), t, step, routine=True)

    def phrase(self, s: dict) -> str:
        """A step as a short verb phrase, for merged and inlined steps."""
        cls = kind_class(s["kind"])
        t = self.text(s)
        m = re.search(r"\[(.*)\]", t, re.S)
        extra = f" using {L(m.group(1))}" if m and cls != "rewrite" else ""
        at = re.search(r"\bat\s+([\w'⊢ ]+)$", t)
        where = f" in {L(at.group(1).strip())}" if at else ""
        if cls == "rewrite":
            return f"rewriting{where} with {L(m.group(1) if m else t)}"
        if cls == "unfold":
            return "unfolding the definitions" + where
        if cls == "auto":
            meth = method_of(s["kind"])
            return {"simplification": "simplifying", "moving casts": "moving casts",
                    "numerical computation": "computing", "algebraic manipulation": "normalizing",
                    "clearing denominators": "clearing denominators"}.get(meth, f"by {meth}") + where + extra
        if cls in ("exact", "apply"):
            return f"by {L(t.split(None, 1)[1] if len(t.split(None, 1)) > 1 else t)}"
        return f"by {L(t)}"

    def flatten(self, steps: list) -> list:
        out = []
        for s in steps:
            if short_kind(s["kind"]) in TRANSPARENT or short_kind(s["kind"]).startswith("tacticNext") \
                    or short_kind(s["kind"]).startswith("case") \
                    or short_kind(s["kind"]) == "ident" \
                    or self.text(s).strip() in (";", "<;>", "·", ".", "]", "by", ""):
                out.extend(self.flatten(s["children"]))
            else:
                out.append(s)
        return out

    # -- main loop
    def process(self, steps: list) -> None:
        for s in steps:
            if not s["before"]:
                continue
            g = s["before"][0]
            sec = self.goal_section.get(g["id"])
            if sec is None:          # a goal we have not seen: attach to the last section used
                sec = self.root
                self.goal_section[g["id"]] = sec
            before_ids = {x["id"] for x in s["before"]}
            new = [a for a in s["after"] if a["id"] not in before_ids]
            item = self.add(sec, Item(self.new_id("i"), "", s))
            item.template, labels = self.template(s, g, new, item)
            if len(new) == 1:
                self.goal_section[new[0]["id"]] = sec
            elif len(new) >= 2:
                for k, a in enumerate(new):
                    lab, head = labels[k] if k < len(labels) else (f"Goal {k + 1}", f"We show {L(a['target'])}.")
                    sub = self.section(lab, head)
                    sub.goal_step = {"before": [g], "after": [a]}
                    item.sub.append(sub)
                    self.goal_section[a["id"]] = sub
            kids = self.flatten(s["children"])
            cls = kind_class(s["kind"])
            if cls == "conv":
                kids = []           # the conv block is one sentence
            if cls == "calc" and item.calc:
                self.calc_blocks(item, kids)
            elif kids:
                self.nested(item, s, kids)

    def calc_chain(self, s: dict) -> list:
        """The steps of a `calc`: relation, justification, byte range of the proof."""
        t = self.text(s)
        m = re.match(r"\s*calc\b", t)
        if not m:
            return []
        body, b0 = t[m.end():], m.end()
        starts = [len(body) - len(body.lstrip())]
        starts += [x.start(1) for x in re.finditer(r"\n([ \t]*_)(?=\s)", body)]
        starts = [st + (len(body[st:]) - len(body[st:].lstrip())) for st in starts]
        kids = self.flatten(s["children"])
        out = []
        for k, st in enumerate(starts):
            en = starts[k + 1] if k + 1 < len(starts) else len(body)
            seg = body[st:en]
            i = top_level_index(seg, ":=")
            rel, prf = (seg[:i].strip(), seg[i + 2:].strip()) if i >= 0 else (seg.strip(), "")
            a = s["start"] + len(t[:b0 + st + (i + 2 if i >= 0 else 0)].encode())
            b = s["start"] + len(t[:b0 + en].encode())
            mine = [c for c in kids if a <= c["start"] < b]
            inline = not mine or (len(mine) <= 2 and all(not self.flatten(c["children"]) and kind_class(c["kind"])
                                                         in ("auto", "rewrite", "unfold", "exact", "apply") for c in mine))
            if not prf:
                why = ""
            elif not mine:
                why = f"by {L(re.sub(r'^by\s+', '', prf))}" if not prf.startswith("by") else f"by {L(prf[2:].strip())}"
            elif inline:
                why = ", then ".join(dict.fromkeys(self.phrase(c) for c in mine))
            else:
                why = "proved below"
            out.append({"rel": rel, "why": why, "start": a, "end": b, "inline": inline, "kids": mine})
        return out

    def calc_blocks(self, item: Item, kids: list) -> None:
        for k, c in enumerate(item.calc):
            if c["inline"] or not c["kids"]:
                continue
            g = c["kids"][0]["before"][0]
            sub = self.section(f"Step {k + 1}", f"We show {L(g['target'])}.")
            sub.goal_step = {"before": [g], "after": []}
            item.sub.append(sub)
            self.goal_section[g["id"]] = sub
            self.process(c["kids"])

    def nested(self, item: Item, s: dict, kids: list) -> None:
        """Children of a step: sub-proofs (a claim's `by` block) or the
        alternatives of `induction ... with`. Each goal the children start on
        that no earlier step produced is a new root."""
        known = set(self.goal_section)
        roots, seen = [], set(known)
        for c in kids:
            if not c["before"]:
                continue
            gid = c["before"][0]["id"]
            if gid not in seen:
                roots.append(c["before"][0])
                seen.add(gid)
            seen.update(a["id"] for a in c["after"])
        if not roots:
            return
        parent = s["before"][0]
        cls = kind_class(s["kind"])
        for k, r in enumerate(roots):
            if len(roots) == 1:
                lab, head = "", ""
            else:
                lab, head = self.case_label(cls, r, parent, k, len(roots))
            sub = self.section(lab, head)
            sub.goal_step = {"before": [parent], "after": [r]}
            item.sub.append(sub)
            self.goal_section[r["id"]] = sub
        self.process(kids)

    def case_label(self, cls: str, goal: dict, parent: dict, k: int, n: int) -> tuple[str, str]:
        tag = goal.get("tag", "")
        nh = new_hyps(parent, goal)
        props = [h for h in nh if h["prop"]]
        data = [h for h in nh if not h["prop"]]
        if cls == "induction" or tag in ("zero", "succ"):
            if tag == "zero" or (not props and k == 0):
                return "Base case", f"We show {L(goal['target'])}."
            vs = ", ".join(L(h["name"]) for h in data)
            hyp = " and ".join(hyp_ref(h) for h in props)
            return ("Inductive step",
                    (f"Let {vs}; " if vs else "") + (f"assume {hyp}; " if hyp else "") + f"we show {L(goal['target'])}.")
        if props:
            return f"Case {k + 1}", "Assume " + " and ".join(hyp_ref(h) for h in props) + "."
        return f"Part {k + 1}", f"We show {L(goal['target'])}."

    # -- templates
    def template(self, s: dict, g: dict, new: list, item: Item) -> tuple[str, list]:
        cls = kind_class(s["kind"])
        t = self.text(s)
        closes = not new and g["id"] not in {a["id"] for a in s["after"]}
        g2 = new[0] if len(new) == 1 else None
        nh = new_hyps(g, g2) if g2 else []
        changed = changed_hyps(g, g2) if g2 else []
        used = [h for h in g["hyps"] if h["prop"] and h["name"] in s.get("used", [])]
        used_txt = " and ".join(hyp_ref(h) for h in used)
        labels: list = []
        item.routine = cls in ("rewrite", "unfold") or (cls in ("auto",) and not closes)

        def goal_now() -> str:
            if g2 is None or g2["target"] == g["target"]:
                return ""
            return f", the goal becomes {L(g2['target'])}"

        def changes() -> str:
            parts = [f"{L(h['name'])} becomes {L(h['type'])}" for h in changed]
            return ("; " + ", ".join(parts)) if parts else ""

        if cls == "sorry":
            item.flags.append("sorry")
            return f"The claim {L(g['target'])} is not proved here (`sorry`).", labels
        if cls == "intro":
            data = [h for h in nh if not h["prop"]]
            props = [h for h in nh if h["prop"]]
            if g2 and g2["target"] == "False" and g["target"].startswith("¬"):
                return "Suppose, towards a contradiction, " + " and ".join(hyp_ref(h) for h in props) + \
                    ". We derive a contradiction.", labels
            parts = []
            if data:
                parts.append("Let " + ", ".join(f"{L(h['name'] + ' : ' + h['type'])}" for h in data))
            if props:
                parts.append(("and assume " if data else "Assume ") + " and ".join(hyp_ref(h) for h in props))
            tail = f"; we show {L(g2['target'])}" if g2 and g2["target"] != g["target"] else ""
            return (" ".join(parts) or "We introduce the variables") + tail + ".", labels
        if cls == "by_cases" and len(new) >= 2:
            props0 = [h for h in new_hyps(g, new[0]) if h["prop"]]
            for k, a in enumerate(new):
                props = [h for h in new_hyps(g, a) if h["prop"]]
                labels.append((f"Case {k + 1}", ("Assume " + " and ".join(hyp_ref(h) for h in props) + ".")
                               if props else f"We show {L(a['target'])}."))
            what = L(props0[0]["type"]) if props0 else "the condition"
            return f"We distinguish whether {what} holds or not.", labels
        if cls == "by_contra":
            return "Suppose, towards a contradiction, " + " and ".join(hyp_ref(h) for h in nh) + ".", labels
        if cls == "obtain":
            m = re.search(r":=\s*(.+)$", t, re.S) or re.search(r"^\S+\s+(.+?)(?:\s+with\b|$)", t, re.S)
            srcx = m.group(1).strip() if m else t
            ty = re.search(r"^obtain\s+\S.*?\s:\s(.+?)\s:=", t, re.S)
            if len(new) >= 2:
                labels = split_labels(g, new)
                return f"We distinguish {len(new)} cases, according to {L(srcx)}.", labels
            data = [h for h in nh if not h["prop"]]
            props = [h for h in nh if h["prop"]]
            what = ", ".join(L(h["name"] + " : " + h["type"]) for h in data)
            facts = " and ".join(hyp_ref(h) for h in props)
            lead = f"There is {what} such that {facts}" if what else f"We have {facts}"
            if ty and s["children"]:
                return lead + " (proved below).", labels
            return lead + f", from {L(srcx)}.", labels
        if cls == "induction":
            m = re.search(r"induction\s+(\S+)", t)
            var = m.group(1) if m else "?"
            if len(new) >= 2:
                for k, a in enumerate(new):
                    labels.append(self.case_label("induction", a, g, k, len(new)))
            return f"We proceed by induction on {L(var)}.", labels
        if cls == "have":
            h = nh[0] if nh else None
            m = re.search(r":=\s*(.+)$", t, re.S)
            prf = m.group(1).strip() if m else ""
            if h is None:
                return f"We record {L(t)}.", labels
            if s["children"] and (prf.startswith("by") or not prf):
                return f"We claim {hyp_ref(h)}.", labels
            if not h["prop"]:
                return f"Let {L(h['name'])} denote {L(h.get('value') or prf)}.", labels
            if self.recursive(prf):
                return f"We have {hyp_ref(h)}, by the claim for a smaller argument ({L(prf)}).", labels
            return f"We have {hyp_ref(h)}, by {L(prf)}.", labels
        if cls == "suffices":
            return f"It suffices to show {L(g2['target'] if g2 else t)}.", labels
        if cls == "refine":
            if len(new) >= 2 or g["target"].startswith("∃"):
                m = re.search(r"⟨\s*([^,⟩]+)", t) or re.search(r"(?:use|exists)\s+(.+)$", t, re.S)
                w = m.group(1).strip() if m else None
                for k, a in enumerate(new):
                    labels.append((f"Claim {k + 1}", f"We show {L(a['target'])}."))
                lead = f"We take {L(w)}" if (w and g["target"].startswith("∃") and w != "?_") else \
                    "We prove the parts separately"
                if len(new) == 1:
                    return lead + f"; it remains to show {L(new[0]['target'])}.", labels
                if not new:
                    return lead + ".", labels
                return lead + (f"; it remains to prove {len(new)} claims." if lead.startswith("We take")
                               else "."), labels
        if cls == "apply":
            lem = t.split(None, 1)[1] if len(t.split(None, 1)) > 1 else t
            if closes:
                return f"{L(g['target'])} follows from {L(lem)}.", labels
            if len(new) >= 2:
                for k, a in enumerate(new):
                    labels.append((f"Claim {k + 1}", f"We show {L(a['target'])}."))
                return f"By {L(lem)}, it suffices to prove {len(new)} claims.", labels
            return f"By {L(lem)}, it suffices to show {L(g2['target'])}.", labels
        if cls == "exact":
            e = t.split(None, 1)[1] if len(t.split(None, 1)) > 1 else t
            return f"{L(g['target'])} follows from {L(e)}.", labels
        if cls == "rewrite":
            m = re.search(r"\[(.*)\]", t, re.S)
            rules = m.group(1) if m else t
            at = re.search(r"\bat\s+(.+)$", t)
            if closes:
                return f"Rewriting with {L(rules)} proves {L(g['target'])}.", labels
            if at and changed and (g2 is None or g2["target"] == g["target"]):
                return f"Rewriting with {L(rules)}{changes()[1:]}.", labels
            return f"Rewriting with {L(rules)}{goal_now() or ''}{changes()}.", labels
        if cls == "unfold":
            if g2 and g2["target"] != g["target"]:
                return f"Unfolding the definitions{goal_now()}{changes()}.", labels
            return f"We unfold the definitions{changes()}.", labels
        if cls == "verb":
            k = short_kind(s["kind"]).lower().replace("_", "")
            verb = next(v for sub, v in VERB.items() if sub in k)
            rest = t.split(None, 1)[1].strip() if len(t.split(None, 1)) > 1 else ""
            if verb.endswith("with"):
                verb += f" {L(rest.split(' using')[0])}" if rest else " the hypothesis"
            if closes:
                return f"{verb}, {L(g['target'])} follows.", labels
            if len(new) >= 2:
                labels = split_labels(g, new)
                return f"{verb}, {len(new)} goals remain.", labels
            return f"{verb}{goal_now() or ''}{changes()}.", labels
        if cls == "calc":
            item.calc = self.calc_chain(s)
            if not item.calc:
                return f"We compute: {L(t)}.", labels
            lines = []
            for k, c in enumerate(item.calc):
                rel = c["rel"] if k == 0 else re.sub(r"^_\s*", "", c["rel"])
                lines.append(f"{L(rel)} ({c['why']})" if c["why"] else L(rel))
            tail = "" if closes else (f"; it remains to show {L(g2['target'])}" if g2 else "")
            return "We compute:\n" + "\n".join(lines) + tail + ".", labels
        if cls == "conv":
            k = short_kind(s["kind"]).lower()
            where = "the left-hand side" if "lhs" in k or re.search(r"^\s*lhs\b", t, re.M) else \
                "the right-hand side" if "rhs" in k or re.search(r"^\s*rhs\b", t, re.M) else "part of the goal"
            at = re.search(r"\bat\s+([\w']+)", t.split("=>")[0])
            if at:
                where = f"{where} of {L(at.group(1))}" if where != "part of the goal" else f"part of {L(at.group(1))}"
            rules = re.findall(r"rw\s*\[([^\]]*)\]", t)
            how = f"with {L(', '.join(rules))}" if rules else "by " + ", ".join(
                dict.fromkeys(method_of(x) for x in re.findall(r"\b(ring_nf|norm_num|simp|field_simp|push_cast)\b", t)) or ["rewriting"])
            if g2 and g2["target"] != g["target"]:
                return f"Rewriting only {where} {how}, the goal becomes {L(g2['target'])}{changes()}.", labels
            return f"Rewriting only {where} {how}{changes()}.", labels
        if cls == "exfalso":
            return "We derive a contradiction.", labels
        if cls == "auto":
            meth = method_of(s["kind"])
            m = re.search(r"\[(.*)\]", t, re.S)
            extra = f" using {L(m.group(1))}" if m else ""
            if "native" in meth:
                item.flags.append("native_decide")
            if closes:
                if g["target"] == "False":
                    return (f"This is a contradiction: {used_txt} cannot all hold ({meth}{extra})."
                            if used_txt else f"The hypotheses are contradictory ({meth}{extra})."), labels
                return f"{L(g['target'])} follows" + (f" from {used_txt}" if used_txt else "") + \
                    f" by {meth}{extra}.", labels
            if g2 is not None:
                verb = {"simplification": "Simplifying", "moving casts": "Moving casts",
                        "numerical computation": "Computing", "algebraic manipulation": "Normalizing",
                        "clearing denominators": "Clearing denominators"}.get(meth, f"Using {meth}")
                return f"{verb}{extra}{goal_now() or ''}{changes()}.", labels
            labels = split_labels(g, new)
            return f"By {meth}{extra}, {len(new)} goals remain.", labels
        # anything else
        if closes:
            return f"{L(g['target'])} follows by {L(t)}.", labels
        if len(new) >= 2:
            labels = split_labels(g, new)
            if all(l[0].startswith("Case") for l in labels):
                return f"Using {L(t)}, we distinguish {len(new)} cases.", labels
            return f"Applying {L(t)} leaves {len(new)} goals.", labels
        return f"Applying {L(t)}{goal_now()}{changes()}.", labels


    def mark_unused(self) -> None:
        """Flag steps that add a fact the finished proof never uses (from the
        extractor's `unused`: checked on the final proof term, not by name)."""
        for it in self.all_items:
            if not (it.step and it.step.get("unused")):
                continue
            st = it.step
            old = {(h["name"], h["type"]) for h in st["before"][0]["hyps"]} if st["before"] else set()
            after = {h["name"]: h["type"] for g in st["after"] for h in g.get("hyps", [])}
            text = self.text(st)
            # only facts the step names itself (`have h`, `intro x h`, patterns):
            # `subst`/`interval_cases` also rewrite hypotheses they never name
            names = [n for n in st["unused"] if (n, after.get(n)) not in old
                     and re.search(r"(?<![\w'.])" + re.escape(n) + r"(?![\w'])", text)]
            if names:
                it.flags.append("unused")
                it.unused = names


def split_labels(g: dict, new: list) -> list:
    """Section labels for the goals of a split: a case per goal when each
    goal has new hypotheses, otherwise the goal itself."""
    return [case_header(g, a, k) for k, a in enumerate(new)]


def case_header(g: dict, a: dict, k: int) -> tuple[str, str]:
    """(label, header) for goal `a` of a split of goal `g`. A split that
    substitutes a value for a variable (`interval_cases n`, `rcases h with
    rfl | rfl`) is named by the substitution, not by the rewritten hypotheses."""
    subs = substitutions(g, a)
    old = {h["name"] for h in g.get("hyps", [])}
    if subs:
        eq = ", ".join(f"{v} = {x}" for v, x in subs)
        props = [h for h in new_hyps(g, a) if h["prop"] and h["name"] not in old]
        return (f"Case {eq}", f"Case {L(eq)}" + ("; assume " + " and ".join(hyp_ref(h) for h in props)
                                                 if props else "") + ".")
    props = [h for h in new_hyps(g, a) if h["prop"]]
    if props:
        return f"Case {k + 1}", "Assume " + " and ".join(hyp_ref(h) for h in props) + "."
    return f"Goal {k + 1}", f"We show {L(a['target'])}."


TOKEN = re.compile(r"[\w'.₀-₉]+|\S")


def substitutions(before: dict, after: dict) -> list:
    """(variable, value) for each variable of `before` that `after` replaced by a value."""
    # `interval_cases n` keeps a (now unused) `n`; `subst` removes it: either way the
    # hypotheses that mentioned the variable now mention one value instead
    cands = [h["name"] for h in before.get("hyps", []) if not h["prop"] and not h["name"].endswith("✝")]
    pairs = [(before.get("target", ""), after.get("target", ""))]
    pairs += [(h["type"], a["type"]) for h in before.get("hyps", []) for a in after.get("hyps", [])
              if a["name"] == h["name"] and a["type"] != h["type"]]
    out = []
    for v in cands:
        vals, kept = set(), False
        for b, a in pairs:
            tb, ta = TOKEN.findall(b), TOKEN.findall(a)
            if v not in tb:
                continue
            if v in ta:
                kept = True
                break
            sm = difflib.SequenceMatcher(a=tb, b=ta, autojunk=False)
            vals |= {" ".join(ta[j1:j2]) for op, i1, i2, j1, j2 in sm.get_opcodes()
                     if op == "replace" and tb[i1:i2] == [v]}
        if not kept and len(vals) == 1:
            val = vals.pop()
            out.append((v, re.sub(r"\(\s+", "(", re.sub(r"\s+\)", ")", val))))
    return out


def fold_label(labels: list) -> str:
    """"Case n = 0", "Case n = 1" -> "Cases n = 0, 1"; "Claim 1", "Claim 3" -> "Claims 1, 3"."""
    m = [re.fullmatch(r"Case (\S+) = (.+)", l) for l in labels]
    if all(m) and len({x.group(1) for x in m}) == 1:
        return f"Cases {m[0].group(1)} = " + ", ".join(x.group(2) for x in m)
    m = [re.fullmatch(r"(\w+) (\d+\w*)", l) for l in labels]
    if all(m) and len({x.group(1) for x in m}) == 1:
        return f"{m[0].group(1)}s " + ", ".join(x.group(2) for x in m)
    return "; ".join(l for l in labels if l)


def fold_header(secs: list) -> str:
    heads = [s.template.rstrip(". ") for s in secs if s.template]
    what = "cases" if all(h.startswith(("Case", "Assume")) for h in heads) else "claims"
    return "; ".join(heads) + f". The same argument settles each of these {len(secs)} {what} (shown for the first)."


def top_level_index(s: str, tok: str) -> int:
    """Index of the first `tok` outside brackets, or -1."""
    depth = 0
    i = 0
    while i < len(s):
        c = s[i]
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif depth == 0 and s.startswith(tok, i):
            return i
        i += 1
    return -1


def split_top(s: str, sep: str) -> list:
    out, depth, cur = [], 0, ""
    for c in s:
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        if c == sep and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += c
    if cur.strip():
        out.append(cur.strip())
    return out


def new_hyps(before: dict, after: dict) -> list:
    """Hypotheses of `after` that `before` lacks. Tactics such as `rw ... at`,
    `subst` and `interval_cases` revert and reintroduce hypotheses under new
    ids, so one with the same name and type as before is not new."""
    fv = {h["fvar"] for h in before.get("hyps", [])}
    old = {(h["name"], h["type"]) for h in before.get("hyps", [])}
    return [h for h in after.get("hyps", []) if h["fvar"] not in fv and (h["name"], h["type"]) not in old
            and not h["name"].endswith("✝")]


def changed_hyps(before: dict, after: dict) -> list:
    old = {h["name"]: h["type"] for h in before.get("hyps", [])}
    return [h for h in after.get("hyps", [])
            if h["name"] in old and old[h["name"]] != h["type"]
            and h["fvar"] not in {x["fvar"] for x in before["hyps"]}]

# ----------------------------------------------------------------------- LLM

LLM_RULES = """You turn the skeleton of a Lean 4 proof into a proof a mathematician would write on paper.

The skeleton was built mechanically from the Lean proof. Its structure is final: you reword it, you do not reorganise it.

Input: the theorem, then a list of entries (section headers and proof sentences). Each has an id and a template. In templates, ⟦...⟧ marks a Lean expression. Each entry also comes with Lean context: goals, hypotheses and the statements of the library lemmas it names.

Write each entry as fluent mathematical English, with all mathematics in LaTeX between $...$.

Rules:
- Keep exactly the mathematical content of each template. Do not add facts, steps or justifications that are not in the template or its context, and do not drop any.
- Never mention Lean, tactics or Lean names (`Nat.mul_le_mul`, `omega`, `simp`, `rfl`). Name a library lemma by what it says, in a few words ("since multiplication is monotone"). Describe the method in words ("by linear arithmetic", "by a direct computation").
- Refer to a hypothesis by its content when it is short, otherwise by its label in parentheses, e.g. (h).
- A lemma with a "label" is proved on the same page: cite it by that label ("by Lemma 2"), not by its name.
- Translate Lean notation faithfully: `Nat`/ℕ is $\\mathbb{N}$, `a % b` is $a \\bmod b$, `↑x` is a cast (usually omit the arrow). If an expression uses natural-number subtraction or division, which truncate in Lean, write it so the meaning is unchanged (e.g. $a \\mathbin{\\dot-} b$, $\\lfloor a/b \\rfloor$) and add a brief note.
- Keep each entry short: one or two sentences. A section header is one short sentence that starts with its label, e.g. "Case 1: $n$ is even." or "Inductive step: assume ... ; we show ...".
- Entries marked routine can be very brief ("Expanding, this becomes $...$.").
- Keep every variable, number, number system (ℕ, ℤ, ℝ, ℤ/nℤ) and negation of the template. Write the variables with the same names. Do not replace an expression by a new name you have not defined in the same sentence.
- A "folded" section header stands for several cases or claims proved by the same argument: name every one of them in the header (e.g. "Cases $n = 0, 1, 2, 4$:"). Its entries carry "same step in the other cases": write each entry once, for all those cases ("In each case, (hn) fails by direct computation.").
- An entry with a "calc" chain is a chain of equalities and inequalities: write it as a display, $$\\begin{aligned} a &= b && \\text{(reason)} \\\\ &\\le c && \\text{(reason)} \\end{aligned}$$, one line per link, keeping every link and reason.
- A "statement_notes" list says where the Lean statement has a quirk (truncating subtraction, division by zero, a junk value). Keep the quirk visible in the statement wording, e.g. "where $a \\mathbin{\\dot-} b$ is truncated subtraction".

Answer with one JSON object and nothing else:
{"statement": "<the theorem statement as a sentence with LaTeX>", "entries": {"<id>": "<text>", ...}}
Give a text for every id."""


PROMPT_CAP = 300_000   # characters; a longer prompt keeps only the hypotheses each entry needs


def goal_brief(g: dict, keep: set | None = None) -> str:
    hs = g.get("hyps", [])
    if keep is not None:
        shown = [h for h in hs if h["name"] in keep]
        hyps = "; ".join(f"{h['name']} : {h['type']}" for h in shown)
        if len(shown) < len(hs):
            hyps += f"{'; ' if shown else ''}… ({len(hs) - len(shown)} other hypotheses)"
        return f"[{hyps}] ⊢ {g.get('target', '?')}"
    hyps = "; ".join(f"{h['name']} : {h['type']}" for h in hs)
    return f"[{hyps}] ⊢ {g.get('target', '?')}"


def user_name(n: str) -> str:
    """`_private.Mod.0.foo` -> `foo`."""
    return re.sub(r"^_private\.(?:[^.]+\.)*?0\.", "", n)


def entries_of(sk: Skeleton, refs: dict, compact: bool = False) -> list:
    """The entries of the skeleton in reading order, as (object, its LLM context). With
    `compact`, each goal shows only the hypotheses its entry names or introduces."""
    entries = []

    def walk_sec(sec: Section):
        if sec.template or sec.label:
            e = {"id": sec.id, "kind": "section header", "label": sec.label, "template": sec.template}
            if sec.folded:
                e["folded"] = len(sec.folded)
            entries.append((sec, e))
        for it in sec.items:
            e = {"id": it.id, "template": it.template}
            if it.routine:
                e["routine"] = True
            if it.variants:
                e["same step in the other cases"] = it.variants[:6]
            if it.calc:
                e["calc"] = True
            if it.step:
                st = it.step
                keep = None
                if compact:
                    keep = idents(it.template) | (idents(sk.text(st)) if "start" in st else set())
                    keep |= {h["name"] for a in st["after"][:3] for h in a.get("hyps", [])} - \
                        {h["name"] for b in st["before"][:1] for h in b.get("hyps", [])}
                if st["before"]:
                    e["goal_before"] = goal_brief(st["before"][0], keep)
                if st["after"]:
                    e["goals_after"] = [goal_brief(a, keep) for a in st["after"][:3]]
                lem = [{"name": c["name"], "statement": c["type"], **({"doc": c["doc"][:300]} if c.get("doc") else {}),
                        **({"label": refs[user_name(c["name"])]} if user_name(c["name"]) in refs else {})}
                       for c in st.get("consts", []) if c.get("type")]
                if lem:
                    e["lemmas"] = lem
            entries.append((it, e))
            for sub in it.sub:
                walk_sec(sub)

    walk_sec(sk.root)
    return entries


def llm_payload(sk: Skeleton, refs: dict | None = None, compact: bool = False) -> str:
    refs = refs or {}
    entries = [e for _, e in entries_of(sk, refs, compact)]
    head = {"theorem": sk.data["signature"], "docstring": sk.data.get("doc", "")}
    if refs.get(sk.data["decl"]):
        head["label"] = refs[sk.data["decl"]]
    if sk.audit_notes:
        head["statement_notes"] = sk.audit_notes
    out = LLM_RULES + "\n\nTHEOREM:\n" + json.dumps(head, ensure_ascii=False) + \
        "\n\nENTRIES:\n" + json.dumps(entries, ensure_ascii=False, indent=1)
    return llm_payload(sk, refs, True) if len(out) > PROMPT_CAP and not compact else out


LEAN_LEFTOVER = re.compile(r"⟦|⊢|\b(?:Nat|Int|Real|Finset|List)\.[a-z_]+|\b[a-z]+(?:_[a-z]+){2,}\b|\bomega\b|\bsimp\b")


def last_json(out: str, keys: tuple = ()) -> dict | None:
    """The last top-level JSON object in an answer (a model may correct itself), preferring
    one with any of `keys`."""
    dec, objs, i = json.JSONDecoder(), [], out.find("{")
    while i != -1:
        try:
            o, end = dec.raw_decode(out, i)
            if isinstance(o, dict):
                objs.append(o)
            i = out.find("{", end)
        except ValueError:
            i = out.find("{", i + 1)
    good = [o for o in objs if not keys or any(k in o for k in keys)]
    return good[-1] if good else None


def ask_llm(prompt: str, llm_cmd: str, what: str, timeout: int = 600, keys: tuple = ()) -> dict | None:
    """Run the LLM command on `prompt`; its JSON answer, cached by command and prompt."""
    key = hashlib.sha256((llm_cmd + "\0" + prompt).encode()).hexdigest()[:20]
    cache = HERE / ".cache" / f"llm-{key}.json"
    if cache.exists():
        out = cache.read_text(encoding="utf-8")
    else:
        print(f"leanpaper: asking the LLM to {what} ...", file=sys.stderr)
        for attempt in range(2):   # a failed call (overload, network) is retried once
            try:
                p = subprocess.run(shlex.split(llm_cmd, posix=os.name != "nt") if os.name != "nt" else llm_cmd,
                                   input=prompt, capture_output=True, text=True, encoding="utf-8",
                                   timeout=timeout, shell=os.name == "nt")
            except subprocess.TimeoutExpired:
                print(f"leanpaper: LLM timed out ({what})", file=sys.stderr)
                return None
            if p.returncode == 0 and "{" in p.stdout:
                break
        out = p.stdout
        if p.returncode != 0 or "{" not in out:
            print(f"leanpaper: LLM failed (exit {p.returncode}, {what})\n{p.stderr[-800:]}", file=sys.stderr)
            return None
        cache.parent.mkdir(exist_ok=True)
        cache.write_text(out, encoding="utf-8")
    try:
        obj = json.loads(out[out.index("{"):out.rindex("}") + 1])
    except ValueError:
        obj = last_json(out, keys)
    if not isinstance(obj, dict):
        print(f"leanpaper: LLM answer is not JSON ({what})", file=sys.stderr)
        return None
    return obj


def polish(sk: Skeleton, llm_cmd: str, timeout: int = 600, refs: dict | None = None) -> str | None:
    obj = ask_llm(llm_payload(sk, refs), llm_cmd, "word the proof", timeout)
    if obj is None:
        print("leanpaper: keeping the templates", file=sys.stderr)
        return None
    ent = obj.get("entries", {})
    for x in sk.all_items + sk.all_sections:
        t = ent.get(x.id)
        if isinstance(t, str) and t.strip():
            x.text = t.strip()
            # hypothesis labels in parentheses, "(heq_of_endpoint)", are how the rules cite facts
            if isinstance(x, Item) and LEAN_LEFTOVER.search(re.sub(r"\$[^$]*\$|\([\w'.]+(?:,\s*[\w'.]+)*\)", "", t)):
                x.flags.append("lean-leftover")
        elif isinstance(x, Item):
            x.flags.append("no-llm-text")
    stmt = obj.get("statement")
    if isinstance(stmt, str):   # the page prints the label itself
        stmt = re.sub(r"^\s*\**(?:Lemma\s*\d+|Theorem)\**\s*[.:]\s*", "", stmt)
        sk.stmt_missing = check_statement(sk.data["signature"], stmt)
    check_wording(sk, refs or {})
    return stmt

# -------------------------------------------------------------- faithfulness
#
# The LLM may drop or change a detail while rewording. Each worded sentence
# is checked against what it was made from: the Lean expressions of its
# template and the goals of its step. The check looks for things that must
# survive any rewording: the variables, the number systems a variable is
# declared in, the modulus of a cast into ℤ/nℤ, the numbers, negations and
# the label of a lemma proved on the same page. A miss does not prove the
# wording wrong (the LLM may say "even" for "% 2 = 0"); it marks the
# sentence for a human to compare with the Lean step.

SET_WORDS = {"ℕ": ("ℕ", "natural"), "ℤ": ("ℤ", "integer"), "ℚ": ("ℚ", "rational"),
             "ℝ": ("ℝ", "real"), "ℂ": ("ℂ", "complex")}
GREEK = {n: chr(0x3b1 + i) for i, n in enumerate(
    "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho "
    "varsigma sigma tau upsilon phi chi psi omega".split())}
GREEK.update(varepsilon="ε", varphi="φ", vartheta="θ", ell="ℓ")
SUBSCRIPT = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")
NUM_WORDS = {"zero": "0", "one": "1", "two": "2", "three": "3", "four": "4", "five": "5", "six": "6",
             "seven": "7", "eight": "8", "nine": "9", "ten": "10", "twice": "2", "double": "2",
             "half": "2", "halve": "2", "square": "2", "squares": "2", "squared": "2", "cube": "3",
             "cubes": "3", "cubed": "3", "even": "2", "odd": "2", "parity": "2", "positive": "0",
             "negative": "0", "nonnegative": "0", "nonzero": "0", "zero": "0", "nonpositive": "0",
             "first": "1", "second": "2", "third": "3", "unit": "1", "units": "1", "trivial": "1",
             "empty": "0", "successor": "1", "predecessor": "1", "next": "1", "consecutive": "1",
             "both": "2", "pair": "2"}
NEG_WORDS = re.compile(r"\\n(?:eq|e|mid|otin|leq|geq|subseteq|exists)\b|\\not\b|\\l?neg\b|[¬≠∉∤]|\bnot?\b|"
                       r"\bnever\b|\bnone\b|\bcannot\b|\bimpossible\b|\bfails?\b|\bfalse\b|contradict|"
                       r"\bnonzero\b|\bdistinct\b|\bdiffer|\bneither\b|\bnor\b|\bunequal\b|n't\b|\bwithout\b|"
                       r"\babsurd|\bexclude|\bneq\b|\bnon[- ]|\birrational\b|\bodd\b", re.I)


# relations, as classes: a < b and b > a are the same claim
REL_LEAN = {"le": r"[≤≥]", "lt": r"(?<![<>=-])[<>](?![=])", "dvd": r"∣", "mod": r"≡|ZMOD|MOD|%"}
REL_TEXT = {"le": r"[≤≥]|\\(?:le|leq|ge|geq|leqslant|geqslant)\b|at most|at least|or equal|nonnegative|"
                  r"non-negative|nonpositive|bounded|maximum|minimum|\bmax|\bmin|\bupper bound|\blower bound",
            "lt": r"(?<![<>=-])[<>](?![=])|\\(?:lt|gt)\b|less than|greater than|smaller|larger|bigger|exceeds|"
                  r"positive|negative|below|above|strictly|\bexceed",
            "dvd": r"∣|\\mid|\\nmid|divid|multiple|factor|divisor",
            "mod": r"≡|\\equiv|\\pmod|\\bmod|\\mod|mod|ℤ\s*/|residue|congruen|remainder|even|odd|parity"}


def norm_text(s: str) -> str:
    """LLM wording with its LaTeX reduced to the symbols Lean prints."""
    s = re.sub(r"\\mathbb\s*\{?\s*([NZQRC])\s*\}?", lambda m: "ℕℤℚℝℂ"["NZQRC".index(m.group(1))], s)
    s = re.sub(r"\\([NZQRC])\b", lambda m: "ℕℤℚℝℂ"["NZQRC".index(m.group(1))], s)
    s = re.sub(r"\\([a-zA-Z]+)", lambda m: " " + GREEK.get(m.group(1), "\\" + m.group(1)) + " ", s)
    s = re.sub(r"\s+'", "'", s)                                  # \theta' -> θ'

    s = re.sub(r"(?<=[^\W\d_])_\{?(\d+)\}?", r"\1", s)            # x_{1} -> x1, as Lean's x₁
    s += " " + " ".join(a + b for a, b in re.findall(r"([^\W\d_]+)_\{?([^\W\d_]\w*)\}?", s))  # s_y -> sy
    s = s.replace("_", " ")
    s = re.sub(r"\\(?:mathrm|operatorname|text|mathit|mathsf)\s*\{([^}]*)\}", r"\1", s)
    return s.translate(SUBSCRIPT)


def lean_parts(t: str) -> list:
    return re.findall(r"⟦(.*?)⟧", t, re.S)


def idents(s: str) -> set:
    return set(re.findall(r"(?<![\w.'])[^\W\d_][\w'₀-₉]*", s.translate(SUBSCRIPT)))


def numbers(s: str) -> set:
    s = re.sub(r"[ℕℤℚℝℂ]", " ", s)
    s = re.sub(r"[\w'.]*[^\W\d][\w'.]*", " ", s.translate(SUBSCRIPT))   # names such as h2, x1, Nat.add_comm
    return set(re.findall(r"\d+", s))


def text_atoms(s: str) -> tuple[set, set, str]:
    # in math mode `4xyz` is 4·x·y·z
    s = re.sub(r"\$[^$]*\$", lambda m: re.sub(r"(?<![\\\w])(\d+)(?=[^\W\d_])", r"\1 ", m.group(0)), s)
    n = norm_text(s)
    words = re.findall(r"[^\W\d_]+", n.lower())
    nums = numbers(n) | {NUM_WORDS[w] for w in words if w in NUM_WORDS}
    toks = set(re.findall(r"[^\W\d_][\w']*", n)) | {t.rstrip("'") for t in re.findall(r"[^\W\d_][\w']*", n)}
    toks |= {re.sub(r"\d+$", "", t) for t in toks}                # p_1 (Lean p.1) -> p
    for m in re.findall(r"\$[^$]*\$", norm_text(s)):          # `xyz`, `abc`: products of variables
        for run in re.findall(r"(?<![\\\w])[^\W\d_]{2,}(?![\w])", m):
            toks |= set(run)
    return toks, nums, n


def required(parts: list, local_vars: set) -> dict:
    """What a faithful wording of these Lean expressions must still contain."""
    req = {"vars": set(), "sets": set(), "nums": set(), "mod": set(), "neg": False, "rels": set(), "setvars": {}}
    for p in parts:
        req["mod"] |= set(re.findall(r"ZMod\s+(\d+)", p))
        # the type a cast lands in is checked once, as a modulus; casts may be omitted
        decl = re.match(r"^\s*([\w'₀-₉]+(?:\s+[\w'₀-₉]+)*)\s*:\s*(.+)$", p, re.S)
        if decl and not decl.group(2).lstrip().startswith("="):
            for c in "ℕℤℚℝℂ":
                if c in decl.group(2) and "↑" not in decl.group(2):
                    req["sets"].add(c)
                    req["setvars"].setdefault(c, set()).update(decl.group(1).split())
            p = decl.group(1)      # `x : Fin n`: the name must stay, its type only as a number system
        # type ascriptions `(τ : α → α)`, `(↑x : ZMod 4)` and binder types may be left implicit
        core = p
        for _ in range(3):
            core = re.sub(r"\s:\s(?:[^()]|\([^()]*\))*?\)", ")", core)
        req["vars"] |= {v for v in idents(core) if v in local_vars}
        req["nums"] |= numbers(core)
        req["neg"] |= bool(re.search(r"[¬≠∉∤]", p))
        req["rels"] |= {k for k, r in REL_LEAN.items() if re.search(r, core)}
    return req


def missing(req: dict, text: str) -> list:
    toks, nums, n = text_atoms(text)
    out = [f"variable {v}" for v in sorted(req["vars"]) if v.translate(SUBSCRIPT) not in toks]
    for c in sorted(req["sets"]):
        if not any(w in n or w in n.lower() for w in SET_WORDS[c]):
            out.append(f"the type {c}")
    for m in sorted(req["mod"]):
        if m not in nums or not re.search(r"mod|ℤ\s*/|≡|\\equiv|residue|congru", n, re.I):
            out.append(f"modulo {m}")
    out += [f"the number {x}" for x in sorted(req["nums"], key=int) if x not in nums
            and x not in ("0", "1")]
    if req.get("allowed") is not None:      # a number the Lean step never mentions: a changed number
        math = " ".join(re.findall(r"\$\$.*?\$\$|\$[^$]*\$", text, re.S))
        math = re.sub(r"(?<![\\\w])(\d+)(?=[^\W\d_])", r"\1 ", math)
        out += [f"a number not in the Lean step ({x})" for x in sorted(numbers(norm_text(math)) - req["allowed"], key=int)]
    if req["neg"] and not NEG_WORDS.search(n):
        out.append("a negation")
    names = {"le": "≤", "lt": "<", "dvd": "∣", "mod": "≡"}
    out += [f"the relation {names[k]}" for k in sorted(req.get("rels", ())) if not re.search(REL_TEXT[k], n, re.I)]
    return out


def check_statement(signature: str, stmt: str) -> list:
    """Compare the worded statement with the Lean signature."""
    sig = re.sub(r"^\s*(?:theorem|lemma|def)\s+\S+", "", signature)
    binders = re.findall(r"[({⦃\[]\s*([^:(){}\[\]⦃⦄]+?)\s*:\s*([^(){}\[\]⦃⦄]+)[)}⦄\]]", sig)
    data = set()
    for names, ty in binders:
        if re.fullmatch(r"\s*[ℕℤℚℝℂ]\s*", ty) or not (re.search(r"Prop\b|Type|Sort|[=<>≤≥∣≠¬∀∃∧∨↔]|\.Is|\bIs[A-Z]", ty)
                                                       or re.match(r"[h_]", names)):
            data |= set(names.split())
    req = required([sig], data)
    req["sets"] = {c for names, ty in binders for c in "ℕℤℚℝℂ"
                   if c in ty and set(names.split()) & data and "↑" not in ty}
    return missing(req, stmt)


def local_names(st: dict) -> set:
    return {h["name"] for g in st["before"][:1] + st["after"] for h in g.get("hyps", [])
            if not h["prop"] and not h["name"].endswith("✝") and not h["name"].startswith("inst")
            and not re.match(r"(?:Type|Sort)\b", h["type"])}


def requirements_of(sk: "Skeleton", x) -> dict:
    """What any faithful wording of this entry must still contain."""
    st = x.step if isinstance(x, Item) else x.goal_step
    locs = local_names(st) if st else set()
    # a justification (`by ⟦term⟧`, `from ⟦h⟧`, `using ⟦lemmas⟧`, the facts after "follows
    # from", the facts that contradict each other) may be paraphrased or cited by label
    cut = re.search(r"follows from|contradiction:|, from ", x.template)
    cut = cut.end() if cut else len(x.template)
    parts = [m.group(2) for m in re.finditer(r"(.{0,16}?)⟦(.*?)⟧", x.template, re.S)
             if not re.search(r"(?:\bby|\bfrom|\busing|\bwith|\bBy|according to)\s*$", m.group(1))
             and m.start(2) < cut]
    if isinstance(x, Item) and st and st["before"] and x.template.startswith(L(st["before"][0]["target"])):
        # "⟦goal⟧ follows ...": the reader knows the goal ("This follows ...")
        parts = [p for p in parts if p != st["before"][0]["target"]]
    req = required(parts, locs)
    if isinstance(x, Item) and x.variants:   # worded once for all cases: keep what every case shares
        for v in x.variants:
            r2 = required(lean_parts(v), locs)
            for k in ("vars", "sets", "nums", "mod", "rels"):
                req[k] &= r2[k]
            req["neg"] = req["neg"] and r2["neg"]
    if isinstance(x, Item) and x.routine:   # routine steps may be abbreviated ("Expanding, ...")
        req["vars"], req["nums"], req["rels"] = set(), set(), set()
    # every number the step's Lean text, goals and statement mention
    ctx = [x.template, sk.data.get("signature", "")] + list(getattr(x, "variants", []))
    if st:
        for g in st.get("before", [])[:1] + st.get("after", []):
            ctx += [g.get("target", "")] + [h["type"] + " " + h.get("value", "") for h in g.get("hyps", [])]
        if st.get("kind") not in ("term", None) and "start" in st:
            ctx.append(sk.text(st))
    if isinstance(x, Section) and x.folded:
        ctx += [s.template for s in x.folded]
    if isinstance(x, Item):
        ctx += [s.template for s in x.sub]
    req["allowed"] = set().union(*(numbers(c) for c in ctx)) | {n for c in ctx for n in re.findall(r"\d+", c)}
    return req


def check_entry(sk: "Skeleton", x, text: str, refs: dict) -> list:
    """What `text`, as the wording of entry `x`, may leave out."""
    miss = missing(requirements_of(sk, x), text)
    if isinstance(x, Item) and x.step:
        labels = {refs[user_name(c["name"])] for c in x.step.get("consts", [])
                  if user_name(c["name"]) in refs and refs[user_name(c["name"])] != refs.get(sk.data["decl"])}
        miss += [f"a citation of {lab}" for lab in sorted(labels) if lab.lower() not in text.lower()]
    return miss


def check_wording(sk: "Skeleton", refs: dict) -> None:
    for x in sk.all_items + sk.all_sections:
        if x.text is None:
            continue
        miss = check_entry(sk, x, x.text, refs)
        if miss:
            x.missing = miss
            if isinstance(x, Item):
                x.flags.append("check")

# -------------------------------------------------------------------- review
#
# The symbol check above cannot see a wrong claim that keeps every symbol
# (≤ for ≥, "even" for "odd", a reason Lean never uses). A second LLM call,
# made without the wording prompt and told to act as a referee, compares each
# worded sentence with the Lean step it came from and lists what does not
# match. Its objections are shown next to the sentence; they are a prompt to
# look, not a verdict.

REVIEW_RULES = """You check a paper proof against the Lean 4 proof it was written from.

The paper proof was written sentence by sentence from a skeleton built mechanically from the Lean proof. Each entry below gives the sentence ("wording") with what it was made from: the skeleton sentence ("template", where ⟦...⟧ marks a Lean expression), the Lean source of the step ("lean"), the goal before the step and the goals after it, and the statements of the library lemmas the step uses. Entries marked "same step in the other cases" stand for several cases proved the same way.

For each entry, decide whether the wording says what the Lean step does. Report a problem when the wording:
- wrong: says something different from the Lean step: another relation or direction (≤ for ≥), operation, number, variable, case, quantifier, hypothesis or conclusion, or a reason that is not the one Lean uses;
- added: asserts a fact, a step or a justification that is in none of the Lean step, its goals and hypotheses, or the lemmas it uses;
- dropped: leaves out a case, a hypothesis or a conclusion of the step that a reader needs.

These are not problems: style; brevity; a lemma named by what it says ("since multiplication is monotone"); a method in words ("by linear arithmetic"); notation that keeps the meaning (ℕ as "natural numbers", a % 2 = 0 as "even", a cast left implicit, x ∈ Set.Icc 1 5 as 1 ≤ x ≤ 5); a routine entry that abbreviates a computation; a fact that is plainly in the goal or hypotheses. Natural-number subtraction and division truncate in Lean: wording that loses this is a problem.

Also compare the worded statement with the Lean signature (and its statement_notes, if any): same hypotheses, same conclusion, same number systems, nothing added.

Answer with one JSON object and nothing else:
{"statement": [{"kind": "wrong|added|dropped", "problem": "..."}], "issues": [{"id": "<entry id>", "kind": "wrong|added|dropped", "problem": "<one sentence: what the wording says, and what Lean has>"}]}
Use empty lists when everything matches. Report only problems you can point to in the Lean data, and only the entry where the problem is."""

DEFAULT_REVIEW_LLM = ('claude -p --model sonnet --strict-mcp-config --tools "" --setting-sources "" '
                      '--system-prompt "You are a meticulous referee. You check that a paper proof says exactly '
                      'what a formal proof proves, no more and no less."')


def review_payload(sk: Skeleton, statement: str | None, refs: dict, compact: bool = False) -> str:
    entries = []
    for x, e in entries_of(sk, refs, compact):
        if x.text is None:
            continue
        e = {"id": e["id"], "wording": x.text, **{k: v for k, v in e.items() if k != "id"}}
        st = x.step if isinstance(x, Item) else x.goal_step
        if isinstance(x, Item) and st and "start" in st:
            e["lean"] = sk.text(st)[:1500]
        if isinstance(x, Section) and st and st.get("before"):
            e["goal"] = goal_brief(st["before"][0])
        entries.append(e)
    head = {"lean_signature": sk.data["signature"], "worded_statement": statement or "(not worded)"}
    if sk.audit_notes:
        head["statement_notes"] = sk.audit_notes
    out = REVIEW_RULES + "\n\nTHEOREM:\n" + json.dumps(head, ensure_ascii=False) + \
        "\n\nENTRIES:\n" + json.dumps(entries, ensure_ascii=False, indent=1)
    return review_payload(sk, statement, refs, True) if len(out) > PROMPT_CAP and not compact else out


def review(sk: Skeleton, statement: str | None, llm_cmd: str, refs: dict | None = None,
           timeout: int = 900) -> bool:
    """Ask a second LLM where the wording departs from Lean; mark those entries."""
    obj = ask_llm(review_payload(sk, statement, refs or {}), llm_cmd, "review the wording", timeout,
                  keys=("issues", "statement"))
    if obj is None:
        return False
    by_id = {x.id: x for x in sk.all_items + sk.all_sections}
    for x in by_id.values():
        x.review = []
        if "review" in getattr(x, "flags", []):
            x.flags.remove("review")
    for p in obj.get("issues", []) or []:
        if not isinstance(p, dict) or p.get("id") not in by_id or not p.get("problem"):
            continue
        x = by_id[p["id"]]
        x.review.append(f"{p.get('kind', 'problem')}: {p['problem']}")
        if isinstance(x, Item) and "review" not in x.flags:
            x.flags.append("review")
    sk.stmt_review = [f"{p.get('kind', 'problem')}: {p['problem']}" for p in obj.get("statement", []) or []
                      if isinstance(p, dict) and p.get("problem")]
    return True

# -------------------------------------------------------------------- repair
#
# When the review objects, the objection goes back to the wording LLM, which
# rewrites only those sentences; the review then reads the new wording. An
# objection that survives keeps its badge; a sentence the review accepts after
# rewording is marked `fixed`, with the objection that led to it.

REPAIR_HEAD = """You reworded a Lean 4 proof into a paper proof. A referee who compared your sentences with the Lean proof objected to some of them. Rewrite each listed sentence (and the statement, if it is listed) so that it says exactly what its Lean step does: fix what the objection points to and keep the rest. If you think an objection is mistaken, still make the sentence precise enough that the point cannot be misread.

The rules of the original task still hold:
"""


def repair_payload(sk: Skeleton, statement: str | None, refs: dict) -> str | None:
    todo = []
    for x, e in entries_of(sk, refs):
        if x.review and x.text is not None:
            todo.append({**e, "current_wording": x.text, "objections": x.review})
    if not todo and not sk.stmt_review:
        return None
    rules = LLM_RULES[LLM_RULES.index("Rules:"):LLM_RULES.index("Answer with")].strip()
    head = {"theorem": sk.data["signature"]}
    if sk.stmt_review:
        head.update(current_statement=statement, statement_objections=sk.stmt_review)
    if sk.audit_notes:
        head["statement_notes"] = sk.audit_notes
    proof = [{"id": x.id, "text": x.text} for x, _ in entries_of(sk, refs) if x.text]
    return (REPAIR_HEAD + rules + "\n\nTHEOREM:\n" + json.dumps(head, ensure_ascii=False)
            + "\n\nTHE WHOLE PROOF AS YOU WORDED IT (for context):\n" + json.dumps(proof, ensure_ascii=False, indent=0)
            + "\n\nSENTENCES TO REWRITE:\n" + json.dumps(todo, ensure_ascii=False, indent=1)
            + '\n\nAnswer with one JSON object and nothing else:\n{"statement": "<new statement, only if it is listed>", '
            '"entries": {"<id>": "<new text>", ...}}\nGive a new text for every listed id.')


def recheck(sk: Skeleton, refs: dict) -> None:
    for x in sk.all_items + sk.all_sections:
        x.missing = []
        if isinstance(x, Item) and "check" in x.flags:
            x.flags.remove("check")
    check_wording(sk, refs)


def repair(sk: Skeleton, statement: str | None, llm_cmd: str, review_cmd: str, refs: dict | None = None,
           timeout: int = 900) -> str | None:
    """Reword what the review objected to, then review again. Returns the statement."""
    refs = refs or {}
    prompt = repair_payload(sk, statement, refs)
    if prompt is None:
        return statement
    obj = ask_llm(prompt, llm_cmd, "reword what the review objected to", timeout)
    if obj is None:
        return statement
    ent = obj.get("entries", {}) or {}
    changed = {}
    for x in sk.all_items + sk.all_sections:
        t = ent.get(x.id)
        if x.review and isinstance(t, str) and t.strip() and t.strip() != x.text:
            changed[x.id] = x.review
            x.before_repair, x.text = x.text, t.strip()
    new_stmt = obj.get("statement")
    if sk.stmt_review and isinstance(new_stmt, str) and new_stmt.strip() and "only if" not in new_stmt:
        sk.stmt_before_repair, sk.stmt_repaired = statement, list(sk.stmt_review)
        statement = re.sub(r"^\s*\**(?:Lemma\s*\d+|Theorem)\**\s*[.:]\s*", "", new_stmt.strip())
        sk.stmt_missing = check_statement(sk.data["signature"], statement)
    recheck(sk, refs)
    if review(sk, statement, review_cmd, refs, timeout):
        for x in sk.all_items + sk.all_sections:
            if x.id in changed:
                x.repaired = changed[x.id]
                if isinstance(x, Item) and not x.review:
                    x.flags.append("fixed")
    return statement

# ------------------------------------------------------------------- summary
#
# The full proof follows Lean step by step, so it is long and low-level. The
# summary states the idea and the proof at paper level, in a few key steps.
# Each key step names the sentences of the full proof it condenses: on the
# page, clicking it opens and highlights them. A second LLM call checks the
# summary against those sentences, as the review checks the sentences against
# Lean. Short proofs (fewer than SUMMARY_MIN sentences) get no summary.

SUMMARY_MIN = 8          # sentences for an idea paragraph
SUMMARY_STEPS_MIN = 14   # sentences for key steps too; a shorter proof is shown in full under its idea

SUMMARY_RULES = """You write the summary of a proof for a mathematician.

Below are a theorem and its full proof, written sentence by sentence from a Lean 4 proof; each sentence has an id and a depth (0 for the main line, more for sub-proofs and cases). The full proof is correct but long and low-level: it follows the Lean proof step by step.

Write:
1. "idea": the idea of the proof in one to three sentences, as a paper would say it before the details.
2. "steps": the proof at the level of a paper, in at most MAXSTEPS key steps. Each step is one or two sentences and lists in "covers" the ids of the sentences of the full proof it condenses. Together the steps cover the whole argument; leave out routine computations and bookkeeping (casts, unfolding, rewriting) unless they are the point.

Rules:
- Every fact in the summary must be stated or directly implied by the sentences the step covers (for the idea: by the full proof). Do not add facts, reasons or intuitions that the full proof does not contain, even true ones.
- Keep the number systems, the hypotheses used, every negation and the direction of every inequality.
- Mathematics in LaTeX between $...$. Never mention Lean, tactics or Lean names. Cite a lemma proved on the same page by its label ("by Lemma 2").

Answer with one JSON object and nothing else:
{"idea": "...", "steps": [{"text": "...", "covers": ["<id>", ...]}, ...]}"""

SUMMARY_REVIEW_RULES = """You check the summary of a proof against the full proof it condenses.

The full proof below was checked sentence by sentence against a Lean 4 proof. Each sentence has an id and, for reference, the skeleton it was worded from, with Lean expressions in ⟦...⟧. The summary has an "idea" paragraph and numbered steps; each step lists in "covers" the ids of the sentences it condenses.

Report a problem when the summary:
- wrong: says something different from the sentences it condenses (another relation or its direction, number, number system, case, quantifier, hypothesis, conclusion or reason);
- added: states a fact, reason or intuition that the sentences it condenses neither contain nor directly imply (for the idea: that the full proof does not contain);
- dropped: a step leaves out a case or hypothesis without which what it says is false.

These are not problems: leaving out routine computations, bookkeeping and detail; rewording; notation that keeps the meaning.

Answer with one JSON object and nothing else:
{"idea": [{"kind": "wrong|added|dropped", "problem": "..."}], "steps": [{"step": <number, from 1>, "kind": "wrong|added|dropped", "problem": "..."}]}
Use empty lists when everything matches."""


def outline(sk: Skeleton, refs: dict, templates: bool = False) -> list:
    out = []

    def walk(sec: Section, depth: int):
        if sec.text is not None:
            out.append({"id": sec.id, "depth": depth, "header": True, "text": sec.text,
                        **({"template": sec.template} if templates else {})})
        for it in sec.items:
            if it.text is not None:
                out.append({"id": it.id, "depth": depth, "text": it.text,
                            **({"routine": True} if it.routine else {}),
                            **({"template": it.template} if templates else {})})
            for s in it.sub:
                walk(s, depth + 1)

    walk(sk.root, 0)
    return out


def summary_head(sk: Skeleton, statement: str | None, refs: dict) -> dict:
    head = {"label": refs.get(sk.data["decl"], "Theorem"), "statement": statement or sk.data["signature"]}
    cites = sorted({refs[user_name(c["name"])] for it in sk.all_items if it.step for c in it.step.get("consts", [])
                    if user_name(c["name"]) in refs and refs[user_name(c["name"])] != head["label"]})
    if cites:
        head["lemmas_on_this_page_it_uses"] = cites
    return head


def summarize(sk: Skeleton, statement: str | None, llm_cmd: str, refs: dict | None = None,
              timeout: int = 900) -> bool:
    refs = refs or {}
    lines = outline(sk, refs)
    if len(lines) < SUMMARY_MIN:
        return False
    rules = SUMMARY_RULES.replace("MAXSTEPS", str(min(8, max(3, len(lines) // 6))))
    if len(lines) < SUMMARY_STEPS_MIN:
        a = rules.index("2. \"steps\"")
        rules = rules[:a] + '2. "steps": an empty list: the proof is short and is shown in full below the idea.' \
            + rules[rules.index("\n", a):]
    prompt = (rules + "\n\nTHEOREM:\n"
              + json.dumps(summary_head(sk, statement, refs), ensure_ascii=False)
              + "\n\nFULL PROOF:\n" + json.dumps(lines, ensure_ascii=False, indent=0))
    obj = ask_llm(prompt, llm_cmd, "summarize the proof", timeout)
    if obj is None or not isinstance(obj.get("idea"), str):
        return False
    ids = {l["id"] for l in lines}
    steps = []
    for s in obj.get("steps", []) or []:
        if isinstance(s, dict) and isinstance(s.get("text"), str):
            steps.append({"text": s["text"].strip(), "covers": [c for c in s.get("covers", []) if c in ids]})
    sk.summary = {"idea": obj["idea"].strip(), "steps": steps}
    return True


def review_summary(sk: Skeleton, statement: str | None, review_cmd: str, refs: dict | None = None,
                   timeout: int = 900) -> bool:
    if not sk.summary:
        return False
    refs = refs or {}
    summ = {"idea": sk.summary["idea"],
            "steps": [{"step": i + 1, **s} for i, s in enumerate(sk.summary["steps"])]}
    prompt = (SUMMARY_REVIEW_RULES + "\n\nTHEOREM:\n" + json.dumps(summary_head(sk, statement, refs), ensure_ascii=False)
              + "\n\nFULL PROOF:\n" + json.dumps(outline(sk, refs, templates=True), ensure_ascii=False, indent=0)
              + "\n\nSUMMARY:\n" + json.dumps(summ, ensure_ascii=False, indent=1))
    obj = ask_llm(prompt, review_cmd, "check the summary", timeout, keys=("idea", "steps"))
    if obj is None:
        return False
    sk.summary["idea_review"] = [f"{p.get('kind', 'problem')}: {p['problem']}" for p in obj.get("idea", []) or []
                                 if isinstance(p, dict) and p.get("problem")]
    for s in sk.summary["steps"]:
        s["review"] = []
    for p in obj.get("steps", []) or []:
        if isinstance(p, dict) and p.get("problem") and isinstance(p.get("step"), int) \
                and 1 <= p["step"] <= len(sk.summary["steps"]):
            sk.summary["steps"][p["step"] - 1]["review"].append(f"{p.get('kind', 'problem')}: {p['problem']}")
    sk.summary["reviewed"] = True
    return True


READ_RULES = """You read the proof sketch of a theorem the way a mathematician reads it: only the theorem and the sketch, without the full proof (which is printed below the sketch, so missing detail is fine).

Report a problem when a part of the sketch is:
- garbled: a formula that is malformed or does not parse as mathematics, a broken, truncated or repeated sentence, or words that stand in for content without saying anything;
- undefined: it uses a symbol, name or object that neither the theorem nor an earlier part of the sketch introduces and whose meaning a reader cannot guess (an internal name such as h₁ or this);
- unclear: a reader cannot make out what the step claims, or about what.

These are not problems: missing justification or detail, terse style, standard notation, a lemma cited by its label, a claim you think is false (another check compares the sketch with the proof).

Answer with one JSON object and nothing else:
{"idea": [{"kind": "garbled|undefined|unclear", "problem": "..."}], "steps": [{"step": <number, from 1>, "kind": "garbled|undefined|unclear", "problem": "..."}]}
Use empty lists when the sketch reads well."""

READ_KINDS = ("garbled", "undefined", "unclear")


def read_summary(sk: Skeleton, statement: str | None, review_cmd: str, refs: dict | None = None,
                 timeout: int = 600) -> bool:
    """A reader who sees only the theorem and the sketch reports what does not read."""
    if not sk.summary:
        return False
    refs = refs or {}
    summ = {"idea": sk.summary["idea"],
            "steps": [{"step": i + 1, "text": s["text"]} for i, s in enumerate(sk.summary["steps"])]}
    prompt = (READ_RULES + "\n\nTHEOREM:\n" + json.dumps(summary_head(sk, statement, refs), ensure_ascii=False)
              + "\n\nSKETCH:\n" + json.dumps(summ, ensure_ascii=False, indent=1))
    obj = ask_llm(prompt, review_cmd, "read the sketch", timeout, keys=("idea", "steps"))
    if obj is None:
        return False

    def note(p):
        kind = p.get("kind") if p.get("kind") in READ_KINDS else "unclear"
        return f"{kind}: {p['problem']}"
    sk.summary.setdefault("idea_review", [])
    sk.summary["idea_review"] += [note(p) for p in obj.get("idea", []) or [] if isinstance(p, dict) and p.get("problem")]
    for p in obj.get("steps", []) or []:
        if isinstance(p, dict) and p.get("problem") and isinstance(p.get("step"), int) \
                and 1 <= p["step"] <= len(sk.summary["steps"]):
            sk.summary["steps"][p["step"] - 1].setdefault("review", []).append(note(p))
    sk.summary["read"] = True
    return True


SUMMARY_FIX_HEAD = """You wrote the summary of a proof below. A referee who compared it with the full proof objected to parts of it. Write the summary again: fix what each objection points to (if a claim cannot be stated exactly from the sentences it covers, state less), and keep the rest. The rules of the original task still hold.

"""
READ_FIX_NOTE = """Some objections come from a reader who saw only the theorem and the summary (garbled, undefined, unclear): make those parts readable on their own, with well-formed formulas and every symbol introduced, without adding facts.

"""


def repair_summary(sk: Skeleton, statement: str | None, llm_cmd: str, review_cmd: str, refs: dict | None = None,
                   timeout: int = 900) -> bool:
    """Rewrite a summary the check objected to, then check it again."""
    sm, refs = sk.summary, refs or {}
    if not sm or not (sm.get("idea_review") or any(s.get("review") for s in sm["steps"])):
        return False
    lines = outline(sk, refs)
    rules = SUMMARY_RULES.replace("MAXSTEPS", str(max(len(sm["steps"]), 1)))
    if not sm["steps"]:
        a = rules.index("2. \"steps\"")
        rules = rules[:a] + '2. "steps": an empty list: the proof is short and is shown in full below the idea.' \
            + rules[rules.index("\n", a):]
    cur = {"idea": sm["idea"], "idea_objections": sm.get("idea_review", []),
           "steps": [{"step": i + 1, "text": s["text"], "covers": s["covers"], "objections": s.get("review", [])}
                     for i, s in enumerate(sm["steps"])]}
    readability = any(o.split(":")[0] in READ_KINDS for o in cur["idea_objections"] + [o for st in cur["steps"]
                                                                                       for o in st["objections"]])
    prompt = (SUMMARY_FIX_HEAD + (READ_FIX_NOTE if readability else "") + rules + "\n\nTHEOREM:\n" + json.dumps(summary_head(sk, statement, refs), ensure_ascii=False)
              + "\n\nFULL PROOF:\n" + json.dumps(lines, ensure_ascii=False, indent=0)
              + "\n\nYOUR SUMMARY, WITH THE OBJECTIONS:\n" + json.dumps(cur, ensure_ascii=False, indent=1))
    obj = ask_llm(prompt, llm_cmd, "rewrite the summary", timeout, keys=("idea", "steps"))
    if obj is None or not isinstance(obj.get("idea"), str):
        return False
    ids = {l["id"] for l in lines}
    objections = sm.get("idea_review", []) + [o for s in sm["steps"] for o in s.get("review", [])]
    sk.summary = {"idea": obj["idea"].strip(), "fixed_from": objections, "before_fix": cur,
                  "steps": [{"text": s["text"].strip(), "covers": [c for c in s.get("covers", []) if c in ids]}
                            for s in obj.get("steps", []) or [] if isinstance(s, dict) and isinstance(s.get("text"), str)]}
    if review_summary(sk, statement, review_cmd, refs) and sm.get("read"):
        read_summary(sk, statement, review_cmd, refs)
    return True


def word_theorem(sk: Skeleton, refs: dict, llm_cmd: str = DEFAULT_LLM, review_cmd: str = DEFAULT_REVIEW_LLM,
                 check: bool = True, fix: bool = True, sketch: bool = True) -> str | None:
    """The whole LLM pipeline for one theorem; returns the worded statement."""
    stmt = polish(sk, llm_cmd, refs=refs)
    if stmt is None:
        return stmt
    if check and review(sk, stmt, review_cmd, refs) and fix \
            and (sk.stmt_review or any(y.review for y in sk.all_items + sk.all_sections)):
        stmt = repair(sk, stmt, llm_cmd, review_cmd, refs)
    if sketch and summarize(sk, stmt, llm_cmd, refs) and check and review_summary(sk, stmt, review_cmd, refs):
        read_summary(sk, stmt, review_cmd, refs)
        if fix:
            repair_summary(sk, stmt, llm_cmd, review_cmd, refs)
    return stmt


def word_count(t: str) -> int:
    """Words of a text, a math span counting as its symbols / 4 (about a word per short formula)."""
    prose = re.sub(r"\$\$.*?\$\$|\$[^$]*\$", " ", t, flags=re.S)
    math = "".join(re.findall(r"\$\$.*?\$\$|\$[^$]*\$", t, flags=re.S))
    return len(prose.split()) + len(re.sub(r"\\[a-zA-Z]+|[\s${}]", "x", math)) // 4

# ---------------------------------------------------------------------- HTML


def tmpl_html(t: str) -> str:
    """Template text without LLM: Lean expressions in code font."""
    out, pos = [], 0
    for m in re.finditer(r"⟦(.*?)⟧", t, re.S):
        out.append(html.escape(t[pos:m.start()]).replace("\n", "<br>"))
        out.append(f"<code>{html.escape(m.group(1))}</code>")
        pos = m.end()
    out.append(html.escape(t[pos:]).replace("\n", "<br>"))
    return "".join(out)


def prose_html(x) -> str:
    if x.text is None:
        return tmpl_html(x.template)
    # keep $...$ for KaTeX, escape the rest; allow `code`
    s = html.escape(x.text)
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", s)


FLAG_NOTE = {
    "unused": "The finished proof never uses a fact introduced here.",
    "sorry": "Not proved: the Lean proof has `sorry` here.",
    "native_decide": "Checked by compiled code, not by Lean's kernel.",
    "lean-leftover": "The wording may still contain Lean notation.",
    "no-llm-text": "No reworded text for this step; showing the template.",
    "check": "Compare this sentence with the Lean step: the wording may leave out",
    "review": "A second LLM, comparing this sentence with the Lean step, objects",
    "fixed": "Reworded after the review objected; the review accepts the new wording",
}


def goals_text(gs: list) -> str:
    if not gs:
        return "no goals left"
    out = []
    for g in gs:
        lines = [f"case {g['tag']}"] if g.get("tag") not in (None, "", "[anonymous]") else []
        lines += [f"{h['name']} : {h['type']}" for h in g.get("hyps", [])]
        lines.append(f"⊢ {g.get('target', '?')}")
        out.append("\n".join(lines))
    return "\n\n".join(out)


def render_theorem(sk: Skeleton, statement: str | None, idx: int, steps_js: dict, label: str = "Theorem",
                   audit: dict | None = None) -> str:
    data, src = sk.data, sk.src
    start, end = data["start"], data["end"]
    line0 = src[:start].count(b"\n") + 1
    code = src[start:end].decode("utf-8", "replace")
    tid = f"t{idx}"

    def line_range(st: dict) -> list:
        a = src[:st["start"]].count(b"\n") + 1 - line0
        b = src[:st["end"]].count(b"\n") + 1 - line0
        return [a, b]

    parts = []

    def item_html(it: Item, keep: bool = False) -> str:
        # `keep`: shown even with routine steps hidden, else the proof would look empty
        cls = ["step"] + (["routine"] if it.routine else []) + (["keep"] if it.routine and (keep or it.sub) else []) + [f"flag-{f}" for f in it.flags]
        sid = f"{tid}-{it.id}"
        if it.step:
            st = it.step
            notes = [FLAG_NOTE[f] + (f" ({', '.join(it.unused)})" if f == "unused" else "")
                     + (f": {', '.join(it.missing)}" if f == "check" else "")
                     + (f": {' / '.join(it.review)}" if f == "review" else "") for f in it.flags if f in FLAG_NOTE]
            if it.variants:
                notes.append(f"The same Lean step closes {len(it.variants) + 1} cases; the goals shown are the first case's.")
            if st.get("kind") == "merged":
                notes.append("Several routine Lean steps, shown as one sentence.")
            if it.repaired:
                notes.append(f"Reworded after the review objected ({' / '.join(it.repaired)}). "
                             f"Earlier wording: {it.before_repair}")
            term = st.get("kind") == "term"
            steps_js[sid] = {"t": tid, "lines": line_range(st),
                             "lean": src[st["start"]:st["end"]].decode("utf-8", "replace"),
                             "before": "(a term, not a tactic: no goal display)" if term else goals_text(st["before"][:1]),
                             "after": "" if term else goals_text(st["after"]), "notes": notes}
        def tip(f):
            return FLAG_NOTE.get(f, f) + (": " + " / ".join(it.review) if f == "review" else "") \
                + (". It objected: " + " / ".join(it.repaired) if f == "fixed" else "")
        badge = "".join(f'<span class="badge b-{f}" title="{html.escape(tip(f))}">{f}</span>'
                        for f in it.flags)
        h = f'<span class="{" ".join(cls)}" data-step="{sid}">{prose_html(it)}{badge}</span> '
        for sub in it.sub:
            if sub.label or sub.template:
                h += sec_html(sub)
            else:   # the proof of a claim: folded, the claim itself stays in the text
                h += f'<details class="claimproof"><summary>proof</summary>{sec_html(sub)}</details>'
        return h

    def sec_html(sec: Section) -> str:
        head = ""
        if sec.label or sec.template:
            lab = f"<em>{html.escape(sec.label)}.</em> " if sec.label and sec.text is None \
                and not sec.template.startswith(("Case", "Step")) else ""
            if sec.missing:
                lab += f'<span class="badge b-check" title="{html.escape("may leave out: " + ", ".join(sec.missing))}">check</span> '
            if sec.review:
                lab += f'<span class="badge b-review" title="{html.escape(FLAG_NOTE["review"] + ": " + " / ".join(sec.review))}">review</span> '
            elif sec.repaired:
                lab += (f'<span class="badge b-fixed" title="{html.escape(FLAG_NOTE["fixed"] + ". It objected: " + " / ".join(sec.repaired) + ". Earlier wording: " + (sec.before_repair or ""))}">fixed</span> ')

            head = f'<p class="sechead" data-sec="{tid}-{sec.id}">{lab}{prose_html(sec)}</p>'
        only_routine = all(it.routine for it in sec.items)
        body = "".join(item_html(it, only_routine) for it in sec.items)
        if sec is sk.root:
            return f'<div class="proofbody">{head}<div class="para">{body}</div></div>'
        return f'<div class="subproof">{head}<div class="para">{body}</div></div>'

    stmt = html.escape(statement) if statement else f"<code>{html.escape(data['signature'])}</code>"
    doc = f'<p class="doc">{html.escape(data["doc"])}</p>' if data.get("doc") and not statement else ""
    if sk.unused_hyps:
        uh = sk.unused_hyps
        hyps = {h["name"]: h["type"] for st in data["steps"][:1] for h in st["before"][0]["hyps"]} \
            if data["steps"] and data["steps"][0]["before"] else {}
        lst = ", ".join(f"<code>{html.escape(n)}" + (f" : {html.escape(hyps[n])}" if n in hyps else "") + "</code>"
                        for n in uh)
        doc += (f'<p class="warn">The proof never uses the hypothesis{"es" if len(uh) > 1 else ""} '
                f'{lst}. The theorem holds without {"them" if len(uh) > 1 else "it"}; '
                f'check that the statement says what was meant.</p>')
    if statement and sk.stmt_missing:
        doc += (f'<p class="check">Check this statement against the Lean signature: its wording may leave out '
                f'{html.escape(", ".join(sk.stmt_missing))}.</p>')
    if statement and sk.stmt_review:
        doc += ('<p class="check">A second LLM, comparing this statement with the Lean signature, objects: '
                + " ".join(f"{html.escape(r)}" for r in sk.stmt_review) + '</p>')
    if statement and sk.stmt_repaired:
        doc += ('<p class="fixednote">The statement was reworded after a second LLM objected: '
                + html.escape(" / ".join(sk.stmt_repaired)) + (' The review accepts the new wording.' if not sk.stmt_review
                                                              else '') + '</p>')
    if audit:
        doc += audit_html(audit)
    proof = f'{sec_html(sk.root)}<p class="qed">∎</p>'
    if sk.summary and not sk.summary["steps"]:
        sm = sk.summary
        unchecked = "" if sm.get("reviewed") else ' <span class="badge b-check" title="The idea was not checked.">unchecked</span>'
        why = " / ".join(sm.get("idea_review", []))
        rb = (f'<span class="badge b-review" title="{html.escape("A second LLM, checking the idea against the proof and for readability, objects: " + why)}">'
              f'review</span>') if why else ""
        fixed = (f'<p class="fixednote">This paragraph was rewritten after a second LLM objected: '
                 f'{html.escape(" / ".join(sm["fixed_from"]))}{"" if why else " It accepts the new one."}</p>'
                 if sm.get("fixed_from") else "")
        proof = (f'<div class="summary"><p class="proofhead"><em>Idea.</em>{unchecked} {html.escape(sm["idea"])}{rb}</p>'
                 f'{fixed}</div>'
                 f'<p class="proofhead"><em>Proof.</em></p>{proof}')
    elif sk.summary:
        sm = sk.summary

        def rbadge(objs):
            if objs:
                why = "A second LLM, checking the summary against the full proof and for readability, objects: " + " / ".join(objs)
                return f'<span class="badge b-review" title="{html.escape(why)}">review</span>'
            return ""
        steps = "".join(f'<li class="sk" data-cover="{" ".join(f"{tid}-{c}" for c in s["covers"])}">'
                        f'{html.escape(s["text"])}{rbadge(s.get("review"))}</li>' for s in sm["steps"])
        n = sum(1 for x in sk.all_items + sk.all_sections if x.text is not None)
        unchecked = "" if sm.get("reviewed") else ' <span class="badge b-check" title="The summary was not checked.">unchecked</span>'
        proof = (f'<div class="summary"><p class="proofhead"><em>Proof sketch.</em>{unchecked} {html.escape(sm["idea"])}'
                 f'{rbadge(sm.get("idea_review"))}</p><ol class="sketch">{steps}</ol>'
                 + (f'<p class="fixednote">This sketch was rewritten after a second LLM, checking it against the full proof and for readability, '
                    f'objected: {html.escape(" / ".join(sm["fixed_from"]))}'
                    + (" It accepts the new sketch." if not (sm.get("idea_review") or any(s.get("review") for s in sm["steps"]))
                       else "") + '</p>' if sm.get("fixed_from") else "")
                 + f'<p class="sumnote">Click a step to see the sentences of the full proof it condenses.</p></div>'
                 f'<details class="full"><summary>Full proof ({n} sentences, each linked to its Lean step)</summary>'
                 f'{proof}</details>')
    else:
        proof = f'<p class="proofhead"><em>Proof.</em></p>{proof}'
    parts.append(f'<section class="thm" id="{tid}"><div class="paper">'
                 f'<p class="stmt"><strong>{html.escape(label)}</strong> <span class="name">({html.escape(data["decl"])})</span>. '
                 f'<span class="stmt-text">{stmt}</span></p>{doc}{proof}</div>')
    lines = code.split("\n")
    lean_lines = "".join(f'<div class="ln" data-l="{i}"><span class="no">{line0 + i}</span>'
                         f'<span class="src">{html.escape(l) or " "}</span></div>' for i, l in enumerate(lines))
    parts.append(f'<div class="lean"><div class="leanhead">{html.escape(data["file"])}</div>'
                 f'<pre class="code">{lean_lines}</pre>'
                 f'<div class="goals"><div class="goalhint">Click a sentence to see its Lean step and goals.</div></div>'
                 f'</div>')
    if data.get("errors"):
        errs = "".join(f"<li>line {e['line']}: {html.escape(e['text'][:300])}</li>" for e in data["errors"])
        parts.append(f'<div class="errors"><strong>Lean reported errors in this file:</strong><ul>{errs}</ul></div>')
    parts.append("</section>")
    return "".join(parts)


PAGE = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__TITLE__</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"></script>
<style>
:root { --ink:#1d1d1f; --muted:#6b6b70; --line:#e4e2dc; --paper:#fffdf8; --hl:#fff1c2; --acc:#7a4b12; }
* { box-sizing: border-box; }
body { margin:0; background:#f4f2ec; color:var(--ink); font: 16px/1.6 "Iowan Old Style","Palatino Linotype",Palatino,Georgia,serif; }
header { padding: 18px 28px 6px; }
header h1 { font-size: 20px; margin: 0; font-weight: 600; }
header p { margin: 4px 0 0; color: var(--muted); font-size: 14px; }
.toolbar { padding: 6px 28px 14px; font: 13px system-ui, sans-serif; color: var(--muted); }
.toolbar label { margin-right: 18px; cursor: pointer; }
.thm { display:grid; grid-template-columns: minmax(0,1.1fr) minmax(0,1fr); gap: 0; margin: 0 28px 28px;
       border:1px solid var(--line); border-radius: 6px; overflow:hidden; background: var(--paper); }
.paper { padding: 22px 28px; }
.stmt { margin-top: 0; }
.stmt .name { font: 12px ui-monospace, Consolas, monospace; color: var(--muted); }
.stmt-text { font-style: italic; }
.doc { color: var(--muted); font-size: 14px; }
.warn { font: 13px/1.5 system-ui, sans-serif; background:#eef2fc; color:#24418a; padding: 6px 10px; border-radius: 4px; }
.check { font: 13px/1.5 system-ui, sans-serif; background:#fff4dc; color:#6b4a00; padding: 6px 10px; border-radius: 4px; }
.audit { font: 13px/1.5 system-ui, sans-serif; padding: 6px 10px; border-radius: 4px; background:#f1f5ee; color:#2f4a22; }
.audit.lv-REVIEW { background:#fff4dc; color:#6b4a00; } .audit.lv-FAIL, .audit.lv-MISLEADING { background:#fde2e1; color:#8a1f1a; }
.audit ul { margin: 2px 0 0 18px; padding: 0; } .audit details { margin-top: 2px; }
.proofhead { margin-bottom: 4px; }
.subproof { margin: 6px 0 6px 6px; padding-left: 14px; border-left: 2px solid var(--line); }
.sechead { margin: 8px 0 2px; } .para { margin: 0 0 1em; }
.step { cursor: pointer; border-radius: 3px; padding: 1px 0; }
.step:hover { background: #f3ead6; }
.step.active { background: var(--hl); }
.routine { color: #555; }
body.hide-routine .routine:not(.keep):not(.cov) { display:none; }
.qed { text-align: right; margin: 0; }
code { font: 0.86em ui-monospace, Consolas, monospace; background:#f1eee6; padding: 0 3px; border-radius: 3px; }
.badge { font: 11px system-ui, sans-serif; margin-left: 4px; padding: 0 5px; border-radius: 8px; background:#eee; color:#444; vertical-align: 1px; }
.b-unused { background:#e8eefc; color:#24418a; } .b-sorry, .b-native_decide { background:#fde2e1; color:#8a1f1a; }
.b-lean-leftover, .b-no-llm-text, .b-check { background:#fff0d0; color:#7a5200; }
.b-review { background:#fde2e1; color:#8a1f1a; } .b-fixed { background:#e3f1df; color:#2f5a22; }
.fixednote { font: 13px/1.5 system-ui, sans-serif; background:#eef6ea; color:#2f5a22; padding: 6px 10px; border-radius: 4px; }
.summary { background:#fbf6ea; border:1px solid #efe4c8; border-radius: 6px; padding: 4px 14px 2px; margin: 10px 0; }
.summary .proofhead { margin-top: 8px; }
ol.sketch { margin: 6px 0 4px; padding-left: 22px; } ol.sketch li { margin: 4px 0; cursor: pointer; border-radius: 3px; }
ol.sketch li:hover { background:#f3ead6; } ol.sketch li.active { background: var(--hl); }
.sumnote { font: 12px system-ui, sans-serif; color: var(--muted); margin: 2px 0 8px; }
details.full > summary { font: 13px system-ui, sans-serif; color: var(--acc); cursor: pointer; margin: 6px 0; }
details.claimproof { display: inline; } details.claimproof > summary { display: inline; font: 12px system-ui, sans-serif;
  color: var(--acc); cursor: pointer; list-style: none; } details.claimproof > summary::before { content: "▸ "; }
details.claimproof[open] > summary::before { content: "▾ "; } details.claimproof[open] { display: block; }
.cov { background: #e6f0ff !important; box-shadow: 0 0 0 2px #e6f0ff; }
.lean { background:#fbfbfa; border-left:1px solid var(--line); display:flex; flex-direction:column; min-width:0; }
.leanhead { font: 12px system-ui, sans-serif; color: var(--muted); padding: 8px 12px; border-bottom:1px solid var(--line); }
pre.code { margin:0; padding: 8px 0; font: 13px/1.5 ui-monospace, Consolas, monospace; overflow-x:auto; }
.ln { display:flex; white-space: pre; } .ln .no { width: 42px; text-align:right; padding-right: 10px; color:#aaa; flex: none; user-select:none; }
.ln.hl { background: var(--hl); }
.goals { border-top:1px solid var(--line); padding: 10px 12px; font: 13px/1.45 ui-monospace, Consolas, monospace; white-space: pre-wrap; flex: 1; }
.goals h4 { font: 600 12px system-ui, sans-serif; color: var(--muted); margin: 8px 0 3px; text-transform: uppercase; letter-spacing: .04em; }
.goals .note { font: 13px system-ui, sans-serif; color: #8a1f1a; }
.goalhint { font: 13px system-ui, sans-serif; color: var(--muted); }
.errors { grid-column: 1 / -1; background:#fdecea; padding: 10px 20px; font: 13px system-ui, sans-serif; }
@media (max-width: 900px) { .thm { grid-template-columns: 1fr; } .lean { border-left:0; border-top:1px solid var(--line);} }
</style></head><body>
<header><h1>__TITLE__</h1><p>__SUB__</p></header>
<div class="toolbar"><label><input type="checkbox" id="routine" checked> show routine steps</label>
<label><input type="checkbox" id="expand"> open every proof</label>
<span>Badges: <span class="badge b-unused">unused</span> a fact the proof never uses &nbsp;
<span class="badge b-check">check</span> the wording may leave out a detail of the Lean step &nbsp;
<span class="badge b-review">review</span> a second LLM says the wording does not match the Lean step (hover or click for why) &nbsp;
<span class="badge b-fixed">fixed</span> reworded after such an objection</span></div>
__BODY__
<script>
const STEPS = __STEPS__;
function esc(s){ return s.replace(/[&<>]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;'}[c])); }
document.querySelectorAll('.step').forEach(el => el.addEventListener('click', ev => {
  ev.stopPropagation();
  const s = STEPS[el.dataset.step]; if (!s) return;
  const thm = document.getElementById(s.t);
  thm.querySelectorAll('.step.active').forEach(x => x.classList.remove('active'));
  el.classList.add('active');
  thm.querySelectorAll('.ln').forEach(x => {
    const l = +x.dataset.l; x.classList.toggle('hl', l >= s.lines[0] && l <= s.lines[1]); });
  const first = thm.querySelector('.ln.hl'); if (first) first.scrollIntoView({block:'nearest'});
  const notes = s.notes.map(n => `<div class="note">${esc(n)}</div>`).join('');
  thm.querySelector('.goals').innerHTML = notes + `<h4>Lean step</h4>${esc(s.lean)}<h4>Goal before</h4>${esc(s.before)}<h4>After</h4>${esc(s.after)}`;
}));
document.querySelectorAll('ol.sketch li').forEach(li => li.addEventListener('click', () => {
  const thm = li.closest('.thm');
  thm.querySelectorAll('.cov').forEach(x => x.classList.remove('cov'));
  thm.querySelectorAll('ol.sketch li.active').forEach(x => x.classList.remove('active'));
  li.classList.add('active');
  const full = thm.querySelector('details.full'); if (full) full.open = true;
  let first = null;
  li.dataset.cover.split(' ').filter(Boolean).forEach(id => {
    const el = thm.querySelector(`[data-step="${id}"],[data-sec="${id}"]`); if (!el) return;
    el.classList.add('cov'); if (!first) first = el;
    for (let d = el.closest('details'); d; d = d.parentElement.closest('details')) d.open = true;
  });
  if (first) first.scrollIntoView({block:'center', behavior:'smooth'});
}));
document.getElementById('expand').addEventListener('change', e => document.querySelectorAll('details').forEach(d => d.open = e.target.checked));
document.getElementById('routine').addEventListener('change', e => document.body.classList.toggle('hide-routine', !e.target.checked));
window.addEventListener('DOMContentLoaded', () => { if (window.renderMathInElement) renderMathInElement(document.body,
  {delimiters:[{left:'$$',right:'$$',display:true},{left:'$',right:'$',display:false}], throwOnError:false}); });
</script></body></html>
"""


AUDIT_ICON = {"FAIL": "❌", "MISLEADING": "🎭", "REVIEW": "🔎", "PASS": "✅"}


def audit_html(v: dict) -> str:
    """leanaudit's verdict on this theorem."""
    lv = v.get("level", "?")
    items = v.get("reasons", []) + v.get("review", [])
    body = "".join(f"<li>{html.escape(x)}</li>" for x in items)
    notes = "".join(f"<li>{html.escape(x)}</li>" for x in v.get("notes", []))
    return (f'<div class="audit lv-{html.escape(lv)}"><strong>leanaudit: {AUDIT_ICON.get(lv, "")} {html.escape(lv)}</strong>'
            + (f"<ul>{body}</ul>" if body else (" (no known red flag in the statement or proof)" if lv == "PASS" else ""))
            + (f"<details><summary>notes</summary><ul>{notes}</ul></details>" if notes else "") + "</div>")


def load_audit(path: Path) -> dict:
    """leanaudit --json output -> {theorem name: verdict}."""
    d = json.loads(path.read_text(encoding="utf-8"))
    out = {}
    for r, v in zip(d.get("reports", []), d.get("verdicts", [])):
        name = r.get("theoremName") or r.get("name")
        if name:
            out[user_name(name)] = v
    return out


def audit_for(audit: dict, decl: str) -> dict | None:
    if decl in audit:
        return audit[decl]
    hits = [v for k, v in audit.items() if k.endswith("." + decl) or decl.endswith("." + k)]
    return hits[0] if len(hits) == 1 else None


def dotted_suffixes(name: str):
    pos = name.find(".")
    while pos >= 0:
        yield name[pos + 1:]
        pos = name.find(".", pos + 1)


def page_audits(audit: dict, decls: list) -> dict:
    """Resolve each page name once, including misses so they stay exact on reuse."""
    missing = {d for d in decls if d not in audit}
    if not missing:
        return audit
    if len(missing) == 1:
        return {d: audit_for(audit, d) for d in set(decls)}

    # Keep only requested suffixes. A repeated suffix is ambiguous even if
    # both audit keys have the same verdict.
    hits = {}
    for key, verdict in audit.items():
        for suffix in dotted_suffixes(key):
            if suffix in missing:
                hits[suffix] = None if suffix in hits else verdict
    for d in missing:
        for suffix in dotted_suffixes(d):
            if suffix in audit:
                hits[d] = None if d in hits else audit[suffix]
    return {d: audit[d] if d in audit else hits.get(d) for d in decls}


def statement_notes(v: dict | None) -> list:
    """The parts of a leanaudit verdict that the statement's wording should keep."""
    if not v:
        return []
    return [x for x in v.get("reasons", []) + v.get("review", []) + v.get("notes", [])
            if re.search(r"truncat|subtraction|division|junk|/ 0|rounds|sqrt|log|default value|clamps|inv", x, re.I)]


def page_labels(decls: list) -> dict:
    """Lemma 1, Lemma 2, ... and Theorem for the last declaration, keyed by
    full and short name."""
    out = {}
    for i, d in enumerate(decls):
        lab = "Theorem" if i == len(decls) - 1 else f"Lemma {i + 1}"
        out[d] = lab
        out.setdefault(d.split(".")[-1], lab)
    return out


def render_page(theorems: list, title: str, sub: str, audit: dict | None = None) -> str:
    steps_js: dict = {}
    decls = [sk.data["decl"] for sk, _ in theorems]
    labels = page_labels(decls)
    matches = page_audits(audit, decls) if audit else {}
    body = "".join(render_theorem(sk, stmt, i, steps_js, labels[sk.data["decl"]],
                                  matches.get(sk.data["decl"]))
                   for i, (sk, stmt) in enumerate(theorems))
    return (PAGE.replace("__TITLE__", html.escape(title)).replace("__SUB__", html.escape(sub))
            .replace("__STEPS__", json.dumps(steps_js, ensure_ascii=False).replace("</", "<\\/"))
            .replace("__BODY__", body))


def skeleton_text(sk: Skeleton) -> str:
    """Plain-text dump of the skeleton, for debugging (--skeleton)."""
    out = []

    def sec(s: Section, ind: int):
        if s.label or s.template:
            out.append("  " * ind + f"[{s.label}] {s.text or s.template}")
        if s is sk.root and sk.unused_hyps:
            out.append(f"  (unused statement hypotheses: {', '.join(sk.unused_hyps)})")
        for it in s.items:
            fl = f"  <{','.join(it.flags)}>" if it.flags else ""
            out.append("  " * (ind + 1) + ("· " if it.routine else "- ") + (it.text or it.template) + fl)
            for sb in it.sub:
                sec(sb, ind + 2)

    sec(sk.root, 0)
    return "\n".join(out)

# ----------------------------------------------------------------------- CLI


def run_audit(project: Path, decls: list, llm_cmd: str | None) -> dict | None:
    """Run leanaudit on the declarations; its statement audit and kernel replay take minutes."""
    la = Path(os.environ.get("LEANAUDIT", HERE.parent / "leanaudit" / "leanaudit.py"))
    if not la.exists():
        print(f"leanpaper: leanaudit not found at {la} (set LEANAUDIT); skipping the audit", file=sys.stderr)
        return None
    out = project / ".lake" / "leanpaper" / "leanaudit.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = [sys.executable, str(la), str(project), *decls, "--json", str(out),
           "--out", str(out.with_suffix(".md")), "--no-build"]
    print("leanpaper: running leanaudit ...", file=sys.stderr)
    p = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8")
    if not out.exists():
        print(f"leanpaper: leanaudit failed (exit {p.returncode}):\n{p.stderr[-1500:]}", file=sys.stderr)
        return None
    return load_audit(out)



def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("project", type=Path, nargs="?", help="Lean project root (has lakefile)")
    ap.add_argument("decls", nargs="*", help="fully qualified declaration names")
    ap.add_argument("--from-json", type=Path,
                    help="skip Lean: render proofs saved earlier with --json (e.g. on another machine)")
    ap.add_argument("--file", type=Path, help="file declaring them (default: search the project)")
    ap.add_argument("--out", type=Path, help="HTML output (default PROJECT/leanpaper.html)")
    ap.add_argument("--no-llm", action="store_true", help="template wording only, no LLM call")
    ap.add_argument("--llm-cmd", default=os.environ.get("LEANPAPER_LLM", DEFAULT_LLM),
                    help="command that reads a prompt on stdin and answers on stdout")
    ap.add_argument("--llm-jobs", type=int, default=4, help="LLM calls in parallel")
    ap.add_argument("--no-review", action="store_true",
                    help="skip the second LLM call that checks the wording against Lean")
    ap.add_argument("--no-repair", action="store_true",
                    help="do not reword the sentences the review objects to")
    ap.add_argument("--no-summary", action="store_true", help="no proof sketch above the full proof")
    ap.add_argument("--review-cmd", default=os.environ.get("LEANPAPER_REVIEW_LLM", DEFAULT_REVIEW_LLM),
                    help="command for the reviewing LLM (same protocol as --llm-cmd)")
    ap.add_argument("--skeleton", action="store_true", help="also print the skeleton as text")
    ap.add_argument("--json", type=Path, help="also write the extracted proof trees here")
    ap.add_argument("--no-cache", action="store_true")
    ap.add_argument("--audit", action="store_true",
                    help="also run leanaudit (next to this repo, or $LEANAUDIT) and show its verdicts")
    ap.add_argument("--audit-json", type=Path, help="show verdicts from an earlier `leanaudit --json` run")
    a = ap.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    theorems, raw, sks = [], [], []
    if a.from_json:
        for data in json.loads(a.from_json.read_text(encoding="utf-8")):
            if a.decls and data["decl"] not in a.decls:
                continue
            raw.append(data)
            sks.append((data["decl"], Skeleton(data, data["_source"].encode("utf-8"))))
        project = a.from_json.parent
        a.decls = [d for d, _ in sks]
    else:
        if not a.project or not a.decls:
            ap.error("give PROJECT and at least one DECL, or --from-json")
        project = a.project.resolve()
        by_file = group_files(project, a.decls, a.file)
        extracted = {}
        for f, ds in by_file.items():
            for d, data in extract(project, f, ds, use_cache=not a.no_cache).items():
                extracted[d] = (f, data)
        sources = {}
        pk = packages(project) if a.json else None
        for d in a.decls:
            f, data = extracted.get(d, (None, {"error": "not extracted"}))
            if "error" in data:
                print(f"leanpaper: {d}: {data['error']}", file=sys.stderr)
                continue
            if f not in sources:
                src = f.read_bytes()
                sources[f] = src, src.decode("utf-8") if a.json else None
            src, source_text = sources[f]
            if a.json:
                raw.append({**data, "_source": source_text, "_packages": pk})
            sks.append((d, Skeleton(data, src)))
    audit = None
    if a.audit_json:
        audit = load_audit(a.audit_json)
    elif a.audit:
        audit = run_audit(project, a.decls, a.llm_cmd if not a.no_llm else None)
    if audit:
        audit = page_audits(audit, [sk.data["decl"] for _, sk in sks])
    for _, sk in sks:
        sk.audit_notes = statement_notes(audit.get(sk.data["decl"])) if audit else []
    if a.no_llm:
        stmts = [None] * len(sks)
    else:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max(1, a.llm_jobs)) as ex:
            refs = page_labels([sk.data["decl"] for _, sk in sks])
            stmts = list(ex.map(lambda x: word_theorem(x[1], refs, a.llm_cmd, a.review_cmd, not a.no_review,
                                                       not a.no_repair, not a.no_summary), sks))
    for (d, sk), stmt in zip(sks, stmts):
        if a.skeleton:
            print(f"== {d}\n{skeleton_text(sk)}\n")
        theorems.append((sk, stmt))
    if a.json:
        a.json.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
    if not theorems:
        return 2
    out = a.out or project / "leanpaper.html"
    title = a.decls[0] if len(a.decls) == 1 else f"{len(a.decls)} theorems"
    sub = "Paper proof generated from the Lean proof. The structure comes from Lean; " + \
          ("the wording from templates (no LLM)." if a.no_llm else "the wording from an LLM, so check it against the Lean side.")
    out.write_text(render_page(theorems, title, sub, audit), encoding="utf-8")
    print(f"leanpaper: wrote {out}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
