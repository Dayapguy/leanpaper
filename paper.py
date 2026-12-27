#!/usr/bin/env python3
"""Write a Lean 4 proof up as a mathematics paper (LaTeX and PDF).

    python paper.py PROJECT DECL [DECL ...] [--file F.lean] [--out paper.pdf]
    python paper.py --from-json proofs.json [--out paper.pdf] [--about "Putnam 1963, Problem A2"]

leanpaper.py translates a proof step by step and shows it next to the Lean code. This
script writes one paper for the whole development: abstract, main result, idea of the
proof, then the argument in the order and at the level of detail a mathematician would
choose. The last declaration given is the main theorem; the others are its lemmas.

 1. A writer LLM gets the Lean source and the proof trees (no wording by leanpaper.py is
    needed) and writes the paper. It may merge, inline, reorder and rename; the
    mathematical route must stay that of the Lean proof.
 2. Two referee LLMs read it: one compares it with the Lean proof, one reads it cold, as a
    mathematician who has only the paper. The writer revises, at most --rounds times.
 3. The paper is compiled. LaTeX errors go back to the writer.

An appendix added by this script, not by the LLM, has the Lean statement of the main theorem
and the Lean name behind each numbered result. Objections left at the end are written to
OUT.review.md, and the paper says how many there are. The appendix also says which axioms the
proof rests on; a proof with a gap anywhere below it is announced at the top of the paper.

OUT.agent.json is the same result for programs (see agentfile.py): statements, the Lean text
behind each step, axioms, versions, and which steps Lean never saw.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import unicodedata
from pathlib import Path

import agentfile
import leanpaper as lp

HERE = Path(__file__).resolve().parent
TREE_CAP = 150_000       # proof trees are added to the Lean source while a prompt stays below this many characters
SOURCE_CAP = 600_000     # no paper for more Lean source than this

DEFAULT_WRITER = ('claude -p --model opus --strict-mcp-config --tools "" --setting-sources "" '
                  '--system-prompt "You are a mathematician who writes clear, well-organized research papers."')
DEFAULT_REFEREE = lp.DEFAULT_REVIEW_LLM

WRITE_RULES = r"""Write a mathematics paper that presents the result proved in the Lean 4 development below.

The reader is a mathematician who has never seen Lean and will never look at the code. They want what they would get from a good paper: what is proved, why it is true, and a complete proof they can check by hand. A line-by-line account of the formal proof is not a paper.

CONTENT
- The last declaration is the main theorem. State it first, in ordinary mathematical language, with exactly the hypotheses and conclusion of the Lean statement: do not strengthen, weaken or generalize it. If a hypothesis of the Lean statement is unusual, keep it.
- The proof must follow the mathematical route of the Lean proof: the same key ideas, constructions and case distinctions. Within that route, reorganize freely. Merge steps, inline trivial lemmas, reorder, choose good notation, turn a contradiction into a direct argument, treat symmetric cases together.
- Drop everything that exists only because of the formalization: casts between number systems, coercions, unfolding, index shifts, truncated subtraction, degenerate cases a mathematician would not mention, restatements of the same fact.
- Where the Lean proof calls automation (nlinarith, decide, simp, positivity, field_simp, ...), give the reason a person would give: the identity, the sum of squares, the residues checked. Compute it yourself and make sure it is correct. Never write that something follows "by nonlinear arithmetic", "by automation" or "by a computer check" when a short human reason exists.
- Where the Lean proof cites a library theorem, cite it by the name mathematicians use. If a cited theorem carries most of the proof, say so plainly in the introduction.
- Every step that is not routine must be justified. Do not claim anything you have not justified or cited as a standard theorem.

ORGANIZATION
- Length follows the mathematics. A result with a half-page proof is a one-page note: abstract, theorem, proof, no subsections, no roadmap. A longer argument gets a first section that states the main result, explains the idea of the proof in a paragraph or two, and says what each section does; then sections that each have a purpose.
- A lemma earns its place by carrying an idea, by being used more than once, or by isolating a computation that would interrupt the argument. Introduce each one with a sentence saying what it is for. Most Lean lemmas should disappear into the text.
- Prose in full sentences and paragraphs. Display important formulas; number only those you refer to. No bullet lists of steps.
- The abstract says what is proved and how, in two to five sentences.

HONESTY
- Use only the background given below. Do not invent history, motivation, attributions, applications or novelty, and do not write a bibliography. If the declaration name or doc comment identifies a known problem (e.g. putnam_1963_a2), you may say where the problem comes from.
- Do not mention Lean, formalization or automation: the script adds a section about that.

LATEX
- The document class is article with amsmath, amssymb, amsthm, mathtools, enumitem, hyperref. Environments: theorem, lemma, proposition, corollary, claim (numbered together within sections), definition, remark, proof. Define no macros and load no packages. No figures.
- Write mathematics in LaTeX commands, never Unicode symbols. Give every numbered result a \label and refer with \cref-free commands: Lemma~\ref{lem:x}, \eqref{eq:y}.
- Start the body with \section. In a one-page note one section, e.g. \section{The result}, is enough."""

FORMAT = r"""Answer in exactly this format, nothing before or after:
===TITLE===
(title, descriptive, without the word "Lean")
===ABSTRACT===
(abstract, LaTeX)
===BODY===
(body, LaTeX, from the first \section to the end of the last proof)
===MAP===
(one line per numbered theorem, lemma, proposition, corollary or claim: its \label | the Lean declaration, or declaration/have-name, that proves it)
===END==="""

LEAN_REFEREE = r"""You referee a mathematics paper that was written from a Lean 4 proof. Lean has checked the formal proof; nobody has checked the paper. You have both.

Report an objection when:
- statement: the main theorem, or a lemma, says something other than what Lean proves (a hypothesis dropped, added, or changed; another number system, quantifier, strictness or constant). A lemma may be more special than the Lean one if that is all the paper uses. Compare the main theorem hypothesis by hypothesis.
- wrong: a formula, inequality, identity, case or reason in the paper is false. Recompute every displayed computation, in particular those that replace a Lean automation call and so do not appear in the Lean proof.
- unsupported: the paper asserts a non-routine fact without a reason, and the Lean proof needed an argument for it that the paper leaves out.
- route: the paper proves something by an essentially different argument from the Lean proof.
- invented: history, attribution, motivation or a citation that is not in the source.

These are not problems: leaving out casts, coercions, index shifts and degenerate cases; merging, reordering or renaming; a standard fact used without proof; an explicit reason where Lean uses automation, if it is correct."""

COLD_REFEREE = r"""You referee a short mathematics paper for a journal. You have only the paper. Read the proof line by line and check it as you would by hand.

Report an objection when:
- wrong: a step, formula or computation is false, or does not follow from what precedes it;
- gap: a non-routine step has no reason, or a case is missing;
- undefined: a symbol or term is used without being introduced;
- reading: the text does not read like a paper. It narrates a list of steps, repeats itself, has a lemma with no visible purpose, states bookkeeping no mathematician would write, or hides the main idea. Say which passage and what to do.

Do not ask for more references, history, generality or motivation, and do not object to brevity in routine computations."""

REFEREE_FORMAT = r"""
Before you report an objection, check that it is right. An empty list is a good answer for a good paper.

Answer with one JSON object and nothing else (escape backslashes):
{"issues": [{"kind": "...", "where": "<short quote from the paper>", "problem": "...", "must_fix": true|false}]}
"must_fix" is true for errors, gaps and wrong statements, false for matters of style."""

REVISE_HEAD = r"""You wrote the paper below. Referees, or the LaTeX compiler, object to it. Revise it: fix what each objection points to and keep the rest. A referee can be mistaken: if an objection is wrong, leave the mathematics as it is but make the passage clear enough that the point cannot be misread. Do not answer the referees in the text. The original instructions still hold.

"""

EXTERNAL = """RESULTS FROM OTHER LEAN LIBRARIES. The development uses these; they are proved there (or defined, if marked def), and their proofs are not shown. The paper must be honest about them. Cite a well-known theorem by its usual name. State any other one precisely, as a numbered lemma, and prove it if there is a short proof you are sure of; otherwise say in the text that it is quoted without proof. In the MAP such a lemma gets the library declaration. Technical ones need no mention.
"""

PREAMBLE = r"""\documentclass[11pt]{article}
\usepackage[margin=1.2in]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{xcolor}
\usepackage{fontspec}
\setmonofont{DejaVuSansMono.ttf}[Scale=0.76]
\usepackage{microtype,enumitem,booktabs,fvextra,newunicodechar}
\newunicodechar{ℓ}{\ensuremath{\ell}}
\newunicodechar{∣}{\ensuremath{\mid}}
\newunicodechar{∤}{\ensuremath{\nmid}}
\usepackage[colorlinks,linkcolor=blue!50!black,urlcolor=blue!50!black]{hyperref}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{claim}[theorem]{Claim}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
"""

PARTS = ("TITLE", "ABSTRACT", "BODY", "MAP")

# ----------------------------------------------------------------- LLM calls


def ask(prompt: str, cmd: str, what: str, good, timeout: int = 1500):
    """Run an LLM command; `good(answer)` parses it, None meaning unusable. Cached like leanpaper.py's calls."""
    key = hashlib.sha256((cmd + "\0" + prompt).encode()).hexdigest()[:20]
    cache = HERE / ".cache" / f"paper-{key}.txt"
    if cache.exists():
        return good(cache.read_text(encoding="utf-8"))
    print(f"paper: asking the LLM to {what} ...", file=sys.stderr)
    err = ""
    for _ in range(2):
        try:
            p = subprocess.run(cmd if os.name == "nt" else lp.shlex.split(cmd), input=prompt, capture_output=True,
                               text=True, encoding="utf-8", timeout=timeout, shell=os.name == "nt")
        except subprocess.TimeoutExpired:
            err = "timed out"
            break
        r = good(p.stdout) if p.returncode == 0 else None
        if r is not None:
            cache.parent.mkdir(exist_ok=True)
            cache.write_text(p.stdout, encoding="utf-8", newline="")
            return r
        err = f"exit {p.returncode}: {(p.stdout.strip() + ' ' + p.stderr.strip())[-600:]}"
    print(f"paper: the LLM call failed ({what}): {err}", file=sys.stderr)
    return None


def parse_paper(out: str) -> dict | None:
    got = {}
    for name, nxt in zip(PARTS, PARTS[1:] + ("END",)):
        m = re.search(rf"^==={name}===[ \t]*\n(.*?)(?=^==={nxt}===|\Z)", out, re.S | re.M)
        if m:
            got[name.lower()] = m.group(1).strip()
    return got if all(got.get(k) for k in ("title", "abstract", "body")) and "===MAP===" in out else None


def parse_issues(out: str) -> list | None:
    obj = lp.last_json(out, ("issues",))
    if obj is None:   # LaTeX backslashes the model forgot to escape
        obj = lp.last_json(re.sub(r'\\(?!["\\/])', r"\\\\", out), ("issues",))
    if obj is None or not isinstance(obj.get("issues"), list):
        return None
    return [i for i in obj["issues"] if isinstance(i, dict) and i.get("problem")]

# ----------------------------------------------------------------- the paper


def source_text(sks: list, about: str | None) -> str:
    """The Lean files and, as far as they fit, the proof trees with their goals."""
    out = [f"BACKGROUND: {about or 'none beyond the names and comments in the source'}",
           f"MAIN THEOREM: {sks[-1].data['decl']}", ""]
    files = {sk.data.get("_source") or sk.src.decode("utf-8"): sk.data.get("file") for sk in reversed(sks)}
    for src in dict.fromkeys(sk.data.get("_source") or sk.src.decode("utf-8") for sk in sks):
        out += [f"LEAN SOURCE ({files[src]}):" if len(files) > 1 else "LEAN SOURCE:", src, ""]
    ext = agentfile.external(sks[-1].data)
    if ext:
        out += [EXTERNAL] + [f"{'/-- ' + x['doc'].strip() + ' -/' + chr(10) if x['doc'] else ''}{x['kind']} {x['statement']}"
                             f"   [module {x['module']}]\n" for x in ext]
    size, left = sum(map(len, out)), 0
    if size > SOURCE_CAP:
        sys.exit(f"paper: {size} characters of Lean source are too many for one paper; name fewer declarations")
    for sk in reversed(sks):
        t = f"PROOF TREE of {sk.data['decl']} (steps with their claims; Lean expressions in ⟦⟧):\n{lp.skeleton_text(sk)}\n"
        if size + len(t) > TREE_CAP:
            left += 1
            continue
        size += len(t)
        out.append(t)
    if left:
        print(f"paper: long proof: {left} of {len(sks)} proof trees are left out of the prompt, the source is complete", file=sys.stderr)
    return "\n".join(out)


def paper_text(d: dict, with_map: bool = True) -> str:
    return "\n".join(f"==={k.upper()}===\n{d.get(k, '')}" for k in ("title", "abstract", "body")
                     + (("map",) if with_map else ()))


def referee(d: dict, source: str, cmd: str) -> list | None:
    """Objections of both referees; None if either gave no answer."""
    a = LEAN_REFEREE + REFEREE_FORMAT + "\n\nTHE LEAN PROOF:\n" + source + "\n\nTHE PAPER:\n" + paper_text(d)
    b = COLD_REFEREE + REFEREE_FORMAT + "\n\nTHE PAPER:\n" + paper_text(d, False)
    with cf.ThreadPoolExecutor(2) as ex:
        ra = ex.submit(ask, a, cmd, "compare the paper with the Lean proof", parse_issues)
        rb = ex.submit(ask, b, cmd, "referee the paper on its own", parse_issues)
        ra, rb = ra.result(), rb.result()
    if ra is None or rb is None:
        return None
    return [{**i, "by": "comparison with Lean"} for i in ra] + [{**i, "by": "cold reading"} for i in rb]


def revise(d: dict, issues: list, source: str, cmd: str) -> dict | None:
    prompt = (REVISE_HEAD + WRITE_RULES + "\n\n" + FORMAT + "\n\n" + source + "\n\nYOUR PAPER:\n" + paper_text(d)
              + "\n\nOBJECTIONS:\n" + json.dumps(issues, ensure_ascii=False, indent=1))
    return ask(prompt, cmd, f"revise the paper ({len(issues)} objections)", parse_paper)


def tex_escape(s: str) -> str:
    return re.sub(r"([_&%#$])", r"\\\1", s.strip())


def body_problems(d: dict) -> list:
    """Things LaTeX does not report but that spoil the page."""
    text, out = d["title"] + d["abstract"] + d["body"], []
    odd = sorted({c for c in text if ord(c) > 0x24F and c not in "–—‘’“”…"})
    if odd:
        out.append(f"Unicode symbols instead of LaTeX commands: {' '.join(odd)}")
    if re.search(r"\\(?:cite|bibliography|newcommand|def|usepackage|includegraphics)\b", text):
        out.append("a citation, bibliography, macro definition, package or figure, which the instructions rule out")
    labels = set(re.findall(r"\\label\{([^}]*)\}", text))
    lost = sorted(set(re.findall(r"\\(?:eq|page|auto)?ref\{([^}]*)\}", text)) - labels)
    if lost:
        out.append(f"references to labels that do not exist: {', '.join(lost)}")
    if re.search(r"\bLean\b|Mathlib|nlinarith|formaliz", text):
        out.append("the text mentions Lean or the formalization")
    return [{"kind": "latex", "where": "", "problem": p, "must_fix": True} for p in out]


def tt(names: list) -> str:
    def one(n):
        t = tex_escape(printable(n))   # long names may break after a dot or an underscore
        return t if len(n) < 25 else t.replace(".", ".\\allowbreak ").replace("\\_", "\\_\\allowbreak ")
    return ", ".join("\\texttt{" + one(n) + "}" for n in names)


def trust_text(sks: list) -> tuple:
    """What Lean guarantees, for the appendix, and a warning for the top of the paper ('' if none is due)."""
    t = agentfile.trust(sks[-1].data)
    scope = " That guarantees the formal statement below, not the wording of this paper."
    if t["status"] == "unknown" and any("sorry" in x.flags for sk in sks for x in sk.all_items):
        t["status"] = "incomplete"
    if t["status"] == "incomplete":
        gap = f" The unproved part is in {tt(t['unproved'])}." if t["unproved"] else ""
        return ("The formal proof is \\emph{incomplete}: it, or a result it uses, has a gap that Lean did not check." + gap,
                "The formal proof behind this paper is incomplete, so the main theorem is not established." + gap)
    if t["status"] == "assumptions":
        extra = [a for a in t["extra_axioms"] if not agentfile.COMPILED.search(a)]
        return (f"Lean accepts the formal proof, but only under additional axioms, which are assumed and not proved: {tt(extra)}."
                + scope, f"The main theorem is proved only under additional assumptions, stated as axioms in Lean: {tt(extra)}.")
    if t["status"] == "compiled":
        return ("Lean accepts the formal proof, trusting compiled code for some computations." + scope, "")
    if t["status"] == "unknown":
        return ("Lean reported no error in the file of the formal proof. The axioms it rests on were not recorded, so a gap in "
                "a result it uses would not show here.", "")
    used = f"uses no axioms beyond Lean's standard ones ({tt(t['axioms'])})" if t["axioms"] else "uses no axioms"
    return f"Lean accepts the formal proof, which {used}." + scope, ""


def assemble(d: dict, sks: list, left: int | None) -> str:
    status, warning = trust_text(sks)
    if warning:
        warning = "\\begin{center}\\fbox{\\parbox{0.9\\textwidth}{\\textbf{Warning.} " + warning + "}}\\end{center}\n"
    check = ("The paper was not refereed." if left is None else
             "Two further language-model passes, one comparing the paper with the formal proof and one reading it alone, "
             + ("ended without objections to the mathematics." if left == 0 else
                f"ended with {left} unresolved objection{'s' if left > 1 else ''}, listed in the accompanying review file."))
    rows = []
    labels = set(re.findall(r"\\label\{([^}]*)\}", d["body"]))
    for line in d.get("map", "").splitlines():
        lab, _, name = line.partition("|")
        lab = lab.strip().strip("`").removeprefix("\\label{").rstrip("}")
        if lab in labels and name.strip():
            env = re.search(r"\\begin\{(theorem|lemma|proposition|corollary|claim)\}(?:\[[^\]]*\])?\s*\\label\{"
                            + re.escape(lab) + r"\}", d["body"])
            if env:
                shown = r"\allowbreak ".join(tex_escape(name).replace("`", "").split(r"\_")).replace(
                    r"\allowbreak ", r"\_\allowbreak ")
                rows.append(f"{env.group(1).capitalize()}~\\ref{{{lab}}} & \\texttt{{{shown}}} \\\\")
    table = ("\n\\medskip\\noindent The numbered results correspond to the following parts of the formal proof.\n"
             "\\begin{center}\\begin{tabular}{@{}lp{0.68\\textwidth}@{}}\\toprule\n" + "\n".join(rows)
             + "\n\\bottomrule\\end{tabular}\\end{center}\n") if len(rows) > 1 else ""
    ext = [x["name"] for x in agentfile.external(sks[-1].data) if x["kind"] == "theorem"]
    if ext:
        status += f" It uses theorems from other Lean libraries besides Mathlib, which Lean checked as well: {tt(ext)}."
    return (PREAMBLE + f"\\begin{{document}}\n\\begin{{center}}{{\\LARGE {d['title']}\\par}}\\end{{center}}\n\\bigskip\n{warning}"
            f"\\begin{{abstract}}\n{d['abstract']}\n\\end{{abstract}}\n\n{d['body']}\n\n"
            "\\appendix\n\\section{Formal statement and how this paper was made}\n"
            "This paper was written by a language model from a proof formalized in Lean~4, using \\texttt{leanpaper}. "
            f"{status} {check} The formal statement of the main theorem is:\n"
            f"\\begin{{Verbatim}}[breaklines,breakanywhere,fontsize=\\small]\n{signature_text(sks)}\n\\end{{Verbatim}}\n{table}"
            "\\end{document}\n")


COMMENT = re.compile(r"/--.*?-/|/-.*?-/|--[^\n]*", re.S)
DEFINITION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
                        r"(?:def|abbrev|structure|inductive|class|notation|infixl?|infixr|instance)\b\s*([\w.'₀-₉]*)")


def definitions_text(sks: list, statement: str) -> str:
    """The definitions of the files that the statement uses, directly or through one another."""
    src = "\n".join(COMMENT.sub("", s.decode("utf-8", "replace")) for s in dict.fromkeys(sk.src for sk in sks))
    blocks = []
    for b in re.split(r"\n(?=[^\s)\]}|:])", src):   # a command starts at the left margin
        m = DEFINITION.match(b)
        if m:
            blocks.append((m.group(1).split(".")[-1], b.strip()))
    def word(name, text):
        return re.search(rf"(?<![\w']){re.escape(name)}(?![\w'])", text)

    def needed(b, seen, used):
        if b[0]:
            return word(b[0], seen)
        tokens = re.findall(r'"([^"]+)"', b[1].split("=>")[0])
        if tokens:   # a notation: its symbols occur
            return all(t.strip() in seen for t in tokens)
        return any(u[0] and word(u[0], b[1]) for u in used)   # an unnamed instance of something used
    used, seen = [], statement
    for _ in blocks:
        new = [b for b in blocks if b not in used and needed(b, seen, used)]
        if not new:
            break
        used += new
        seen += "\n".join(b[1] for b in new)
    return "".join(b[1] + "\n\n" for b in blocks if b in used)


def printable(s: str) -> str:
    """Lean text with the characters the monospaced font lacks replaced by plain ones."""
    s = s.replace("\U0001d4c1", "ℓ").replace("⦃", "{{").replace("⦄", "}}")   # {{x}} is Lean's own ASCII form
    return "".join(unicodedata.normalize("NFKC", c) if ord(c) > 0xFFFF else c for c in s)


def signature_text(sks: list) -> str:
    """The statement as written in the source, without its proof and comments, after the definitions it uses."""
    sk = sks[-1]
    d = sk.data
    code = sk.src[d["start"]:d["end"]].decode("utf-8", "replace")
    steps = d.get("steps") or []
    if steps:
        code = sk.src[d["start"]:steps[0]["start"]].decode("utf-8", "replace")
    code = re.sub(r":=\s*(?:by\s*)?$", "", COMMENT.sub("", code).strip()).strip()
    code = re.sub(r"^(?:set_option \S+ \S+ in\s+)+", "", code)
    return printable(definitions_text(sks, code) + code).replace("\\end{Verbatim}", "")

# ----------------------------------------------------------------- LaTeX


def tex_command() -> list | None:
    if os.environ.get("LEANPAPER_TEX"):
        return lp.shlex.split(os.environ["LEANPAPER_TEX"], posix=os.name != "nt")
    local = HERE / ".tools" / "tectonic" / ("tectonic.exe" if os.name == "nt" else "tectonic")
    tectonic = str(local) if local.exists() else shutil.which("tectonic")
    if tectonic:
        return [tectonic, "-X", "compile", "--keep-logs"]
    if shutil.which("latexmk"):
        return ["latexmk", "-xelatex", "-interaction=nonstopmode", "-halt-on-error"]
    return None


def compile_tex(tex: Path) -> list | None:
    """Compile; the errors as objections ([] if fine), or None if there is no LaTeX here."""
    cmd = tex_command()
    if cmd is None:
        return None
    p = subprocess.run([*cmd, tex.name], cwd=tex.parent, capture_output=True, text=True, encoding="utf-8",
                       errors="replace", timeout=900)
    log = tex.with_suffix(".log")
    text = log.read_text(encoding="utf-8", errors="replace") if log.exists() else p.stdout + p.stderr
    for ext in (".log", ".aux", ".out", ".fls", ".fdb_latexmk", ".xdv"):
        tex.with_suffix(ext).unlink(missing_ok=True)
    out = []
    if p.returncode != 0:
        errs = re.findall(r"^! .*?(?=^\S*\n\n|\Z)", text, re.S | re.M)
        out.append("LaTeX error: " + (errs[0][:700] if errs else (p.stderr or text)[-700:]))
    lost = sorted(set(re.findall(r"Missing character: There is no (\S+)", text)))
    if lost:
        print(f"paper: characters missing from the font in {tex.name}: {' '.join(lost)}", file=sys.stderr)
    over = [float(x) for x in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\) (?:in paragraph|detected)", text)]
    if any(x > 12 for x in over):
        where = re.findall(r"Overfull \\hbox \((?:\d{2,}[\d.]*)pt too wide\)[^\n]*\n([^\n]*)", text)
        out.append(f"{sum(x > 12 for x in over)} lines run into the margin (the widest by {max(over):.0f}pt); break the "
                   f"formulas over several lines or display them. Near: " + " // ".join(w[-120:] for w in where[:4]))
    return [{"kind": "latex", "where": "", "problem": o, "must_fix": True} for o in out]

# ----------------------------------------------------------------- driver


def write_paper(sks: list, tex: Path, about: str | None = None, writer: str = DEFAULT_WRITER,
                ref_cmd: str = DEFAULT_REFEREE, rounds: int = 2, agent: bool = True) -> dict | None:
    source = source_text(sks, about)
    d = ask(WRITE_RULES + "\n\n" + FORMAT + "\n\n" + source, writer, "write the paper", parse_paper)
    if d is None:
        return None
    history, left = [], None
    for r in range(rounds + 1):
        issues = referee(d, source, ref_cmd) if rounds else []
        if issues is None:
            left = None
            break
        issues = body_problems(d) + issues
        tex.write_text(assemble(d, sks, 0), encoding="utf-8", newline="\n")
        issues = (compile_tex(tex) or []) + issues
        history.append(issues)
        left = [i for i in issues if i.get("must_fix")]
        # style remarks are worth one revision, not a loop
        if r == rounds or not issues or (r > 0 and not left):
            break
        new = revise(d, issues, source, writer)
        if new is None:
            break
        d = new
    n = None if left is None or not rounds else len(left)
    tex.write_text(assemble(d, sks, n), encoding="utf-8", newline="\n")
    final = compile_tex(tex)
    report = [f"# Referee reports: {d['title']}", ""]
    for r, issues in enumerate(history):
        report += [f"## {'First version' if r == 0 else f'After revision {r}'}: {len(issues)} objections", ""]
        report += [f"- **{i.get('kind')}**{'' if i.get('must_fix') else ' (style)'}, {i.get('by', 'LaTeX')}: {i['problem']}"
                   + (f" At: \"{i['where']}\"" if i.get("where") else "") for i in issues] + [""]
    tex.with_suffix(".review.md").write_text("\n".join(report), encoding="utf-8", newline="\n")
    companion = None
    if agent:
        companion = agentfile.build(d, sks, ask, ref_cmd, {
            "kind": "two language models, one comparing with Lean, one reading the paper alone" if rounds else "none",
            "objections_per_round": [len(h) for h in history], "unresolved": n,
            "open": [{k: i.get(k) for k in ("kind", "where", "problem")} for i in left or []]},
            tex.read_text(encoding="utf-8"), signature_text(sks))
        tex.with_suffix(".agent.json").write_text(agentfile.dump(companion), encoding="utf-8", newline="\n")
    return {"paper": d, "history": history, "left": n, "latex": final, "agent": companion}


def module_name(project: Path, f: Path) -> str:
    return ".".join(f.resolve().relative_to(project).with_suffix("").parts)


def collect(project: Path, decl: str, file: Path, jobs: int = 2) -> list:
    """`decl` and every theorem of the project below it, in dependency order, `decl` last."""
    t = lp.lean_trust(project, module_name(project, file), decl)
    main_data = lp.extract(project, file, [decl]).get(decl, {"error": "not extracted"})
    if "error" in main_data:
        sys.exit(f"paper: {decl}: {main_data['error']}")
    main_data["trust"] = t or main_data.get("trust")
    known = {d["name"]: d for d in agentfile.declarations(main_data)}

    def path(d):
        f = file if not d["module"] else project / (d["module"].replace(".", "/") + ".lean")
        return f if f.exists() else None   # None: from a package outside the project
    order, seen = [], set()

    def visit(n):
        if n in seen:
            return
        seen.add(n)
        for u in known[n]["uses"]:
            if u in known:
                visit(u)
        order.append(n)
    visit(main_data["decl"] if main_data["decl"] in known else next(iter(known), decl))
    by_file: dict = {}
    for n in order[:-1]:
        f = path(known[n])
        if f and known[n]["kind"] == "theorem":
            by_file.setdefault(f, []).append(n)
    with cf.ThreadPoolExecutor(jobs) as ex:
        got = list(ex.map(lambda x: (x[0], lp.extract(project, x[0], x[1])), by_file.items()))
    data = {n: (f, d) for f, ds in got for n, d in ds.items()}
    out = []
    for n in order[:-1]:
        if n in data:
            f, d = data[n]
            if "error" in d:
                print(f"paper: {n} is left out: {d['error']}", file=sys.stderr)
                continue
            d["trust"] = None   # read off the file alone; the record of the main theorem covers it
            out.append((f, d))
    out.append((file, main_data))
    print(f"paper: {decl} uses {len(out) - 1} theorems of the project, in {len({f for f, _ in out})} files", file=sys.stderr)
    pk = lp.packages(project)
    sources = {}
    sks = []
    for f, d in out:
        if f not in sources:
            src = f.read_bytes()
            sources[f] = src, src.decode("utf-8")
        src, d["_source"] = sources[f]
        d["_packages"] = pk
        sks.append(lp.Skeleton(d, src))
    return sks


def declaration_batches(paths: dict, decls: list):
    """Keep adjacent requests together without crossing a file or alias boundary."""
    batch, shorts, size = [], set(), 0
    for name in dict.fromkeys(decls):
        short = name.split(".")[-1]
        cost = len(name.encode("utf-8")) + 1
        if batch and (paths[name] != paths[batch[0]] or short in shorts
                      or len(batch) >= 16 or size + cost > 8192):
            yield paths[batch[0]], batch
            batch, shorts, size = [], set(), 0
        batch.append(name)
        shorts.add(short)
        size += cost
    if batch:
        yield paths[batch[0]], batch


def collect_named(base: Path, decls: list, file: Path | None) -> list:
    """Stop at the first failed request and retain the original paper order."""
    groups = lp.group_files(base, decls, file)
    paths = {name: path for path, names in groups.items() for name in names}
    pk = lp.packages(base)
    sources, extracted = {}, {}
    batches = declaration_batches(paths, decls)
    sks = []
    for name in decls:
        if name not in extracted:
            path, names = next(batches)
            if path not in sources:
                sources[path] = path.read_bytes()
            results = lp.extract(base, path, names)
            for requested in names:
                extracted[requested] = results.get(requested, {"error": "not extracted"})
        data = extracted[name]
        if "error" in data:
            sys.exit(f"paper: {name}: {data['error']}")
        sks.append(lp.Skeleton({**data, "_packages": pk}, sources[paths[name]]))
    return sks


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("project", type=Path, nargs="?", help="Lean project root (has lakefile)")
    ap.add_argument("decls", nargs="*", help="the main theorem alone (its lemmas are found automatically), or the declarations to use, main theorem last")
    ap.add_argument("--from-json", type=Path, help="proofs saved earlier with leanpaper.py --json")
    ap.add_argument("--file", type=Path, help="file declaring them (default: search the project)")
    ap.add_argument("--out", type=Path, help="PDF output (default paper.pdf next to the input); .tex goes next to it")
    ap.add_argument("--about", help="background the introduction may use (where the problem comes from, ...)")
    ap.add_argument("--save-json", type=Path, help="save the extracted proofs here for --from-json and stop (no LLM)")
    ap.add_argument("--jobs", type=int, default=2, help="Lean files elaborated at the same time")
    ap.add_argument("--rounds", type=int, default=2, help="rounds of refereeing and revision (0: none)")
    ap.add_argument("--no-agent", action="store_true", help="do not write the companion file for programs (one LLM call)")
    ap.add_argument("--writer-cmd", default=os.environ.get("LEANPAPER_WRITER_LLM", DEFAULT_WRITER))
    ap.add_argument("--referee-cmd", default=os.environ.get("LEANPAPER_REVIEW_LLM", DEFAULT_REFEREE))
    a = ap.parse_args(argv)
    sks = []
    if a.from_json:
        if a.project:   # with --from-json every positional argument is a declaration
            a.decls = [str(a.project), *a.decls]
        for data in json.loads(a.from_json.read_text(encoding="utf-8")):
            if not a.decls or data["decl"] in a.decls:
                sks.append(lp.Skeleton(data, data["_source"].encode("utf-8")))
        base = a.from_json.parent
    else:
        if not a.project or not a.decls:
            ap.error("give PROJECT and at least one DECL, or --from-json")
        base = a.project.resolve()
        if len(a.decls) == 1:
            f = (a.file if a.file.is_absolute() else base / a.file) if a.file else lp.find_file(base, a.decls[0])
            sks = collect(base, a.decls[0], f, a.jobs)
        else:
            sks = collect_named(base, a.decls, a.file)
    if not sks:
        sys.exit("paper: no declarations")
    if a.save_json:
        a.save_json.write_text(json.dumps([{**sk.data, "_source": sk.src.decode("utf-8")} for sk in sks], ensure_ascii=False),
                               encoding="utf-8")
        print(f"paper: saved {len(sks)} proofs in {a.save_json}", file=sys.stderr)
        return 0
    tex = (a.out or base / "paper.pdf").with_suffix(".tex").resolve()
    r = write_paper(sks, tex, a.about, a.writer_cmd, a.referee_cmd, a.rounds, not a.no_agent)
    if r is None:
        return 2
    counts = " -> ".join(str(len(h)) for h in r["history"])
    print(f"paper: objections per round {counts or 'none asked'}; unresolved: {r['left']}", file=sys.stderr)
    trusted = agentfile.trust(sks[-1].data)
    print(f"paper: formal proof: {trusted['status']}; axioms: {trusted['axioms']}", file=sys.stderr)
    if r["agent"]:
        steps = r["agent"]["steps"] or []
        print("paper: steps: " + ", ".join(f"{sum(s['basis'] == b for s in steps)} {t}" for b, t in (
            ("lean", "stated in Lean"), ("writer", "by the writer"), ("cited", "cited")))
            + f"; links dropped: {r['agent']['steps_dropped']}", file=sys.stderr)
    if r["latex"] is None:
        print(f"paper: wrote {tex}; no LaTeX found (install tectonic, or set LEANPAPER_TEX) so no PDF", file=sys.stderr)
    elif not tex.with_suffix(".pdf").exists() or any("LaTeX error" in i["problem"] for i in r["latex"]):
        print(f"paper: LaTeX failed on {tex}: {r['latex']}", file=sys.stderr)
        return 1
    else:
        print(f"paper: wrote {tex.with_suffix('.pdf')}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
