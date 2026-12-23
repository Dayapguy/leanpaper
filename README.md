# leanpaper

> [!WARNING]
> **Vibe-coded and early.** Written almost entirely by AI coding agents. The
> wording of the paper proof comes from an LLM: check it against the Lean side
> (click any sentence) and at its `check` and `review` badges. The proof sketch is checked
> by an LLM against the full proof, not by Lean. Tested on 13 small core-Lean examples,
> 8 AI-written Mathlib files (Goedel-Prover-V3 agent) and 9 PutnamBench solutions (GPT-5.5 agent).

Turns a Lean 4 proof into a proof a human can read, the way it would be
written in a paper, next to the Lean source it came from.

```
python leanpaper.py PROJECT Decl.name [Decl.name ...] [--out proof.html] [--no-llm] [--no-review] [--no-repair] [--no-summary] [--skeleton] [--audit]
```

`--audit` also runs [leanaudit](../leanaudit) (next to this repo, or `$LEANAUDIT`) and shows
its verdict above each proof; `--audit-json F` shows verdicts from an earlier `leanaudit --json` run.

Sample output: [examples/leanpaper.html](examples/leanpaper.html) (open it in a browser).

More pages: the generated Goedel-Prover-V3 pages and their skeleton JSON are in the release
[`data-2026-12-14`](https://github.com/Dayapguy/leanpaper/releases/tag/data-2026-12-14)
(`leanpaper-goedel-out.tar.gz`; derived from Goedel-Prover-V3's data, CC-BY-SA-4.0, so these files
are CC-BY-SA-4.0 too). The PutnamBench solution files have no license, so their pages are not
redistributed: rebuild them with `bench/setup.sh` and `bench/runall.sh`.

## A real paper instead of a translation: `paper.py`

```
python paper.py PROJECT Main.theorem --out paper.pdf                  # its lemmas are found automatically, in all files
python paper.py PROJECT Lemma.a Lemma.b Main.theorem --out paper.pdf  # or name them yourself
python paper.py PROJECT Main.theorem --save-json proofs.json          # Lean only: on a machine without an LLM
python paper.py --from-json proofs.json --about "Putnam 1963, Problem A2" --out paper.pdf
```

The page described below follows Lean step by step. `paper.py` writes one LaTeX paper (and PDF)
for the whole development, the last declaration being the main theorem: abstract, main result,
idea of the proof, then the argument at the level of detail a mathematician would choose. Most
Lean lemmas disappear into the text, and automation (`nlinarith`, `decide`) is replaced by a
reason a person can check. It does not need the step-by-step wording, so it takes 4 LLM calls when
the referees have no objection, up to 10 with two revisions (writer: Opus, referees: Sonnet;
`--writer-cmd`, `--referee-cmd`).

Two referees read each version, one with the Lean proof and one with only the paper; the writer
revises at most `--rounds` times. The reports are in `paper.review.md`. An appendix written by the
script has the formal statement, the definitions it uses, and the Lean name of each lemma. Lean
checks the formal proof, **not the paper**. The PDF needs [tectonic](https://tectonic-typesetting.github.io)
(on PATH or in `.tools/tectonic/`) or latexmk with XeLaTeX; without them only the `.tex` is written.

Results (2026-12-21) on the 15 test files below (`bench/papers.sh`): 15 papers of 1 to 4 pages, all
compile, 13 without objections to the first version, 2 revised (B1, B3), none left unresolved. The
algebra of the longest (A73, a sum of three square roots) was re-derived by the writer, since Lean
only says `nlinarith` and `field_simp`; every formula was confirmed separately in exact arithmetic.
Referee test (`bench/papercheck.py`): an LLM planted one subtle error in each of 12 papers (false
statement, wrong computation, invalid reason); the cold reader caught 12, the comparison with
Lean 11. No mathematician has rated the papers yet.

### Is the formal proof complete?

The appendix names the axioms the main theorem rests on, read off Lean's checked environment. If
anything below it is unproved (`sorry`), in whichever file, or if it needs an axiom of its own, a
warning opens the paper and names the culprit. `python bench/trustcheck.py` tries nine cases in one file
(a gap in a helper, two levels down, in a private lemma, in another file, in a definition, an extra
axiom, `native_decide`, two sound proofs), two across files of Lean's module system, which hides
imported proofs, and two that go through another package: all thirteen are reported correctly. The project must be built (`lake build`).
There is no independent kernel replay; use leanaudit for that. Proofs saved by an older `--json` have no axiom record,
and the paper then says so.

### For AI agents: `paper.agent.json`

Next to each paper (one more LLM call; `--no-agent` to skip), for a program that wants to check or
reuse the result (`agentfile.py`):

- the main theorem as Lean states it, axioms, gaps, Lean version, exact package revisions;
- every numbered result: LaTeX statement and proof, the results it uses, its Lean declarations;
- every step of the proofs, marked `lean` (Lean states and proves it, with the line), `writer` (the
  paper's own reasoning, which Lean never saw: check these first) or `cited`;
- the declarations the proof depends on, and the Lean source itself if it is short (60,000 characters).

The script verifies that each quoted passage and Lean line exists. That the two say the same is an
LLM's judgment. On the 15 test papers: 368 steps, 219 `lean`, 129 `writer`, 20 `cited`.

Does it help? `bench/agentcheck.py` (2026-12-22, 12 papers, Haiku as the reader, no tools):

| The reader gets | planted error found | sound paper accepted | exam: statement | proof | relation to Lean |
|---|---|---|---|---|---|
| paper | 10/12 | 6/6 | 24/24 | 23/24 | 18/24 |
| Lean source | | | 23/24 | 24/24 | 24/24 |
| paper + Lean source | 12/12 | 6/6 | 22/24 | 24/24 | 24/24 |
| paper + agent file | 12/12 | 6/6 | 24/24 | 24/24 | 24/24 |

So a reader without the Lean text misses errors, and one with it does not. **The agent file is not
shown to beat the plain Lean source**: the test is too easy (short proofs, near-perfect scores), and
the file is about 3.5 times as long as the source. The exam was written by one LLM and
answered independently by a second call of the same model, which agreed on all 72 questions.

### A long proof

[math-inc/Erdos1196](https://github.com/math-inc/Erdos1196) (Apache-2.0, AI-written, Lean 4.30): the
main theorem, its 118 lemmas in 12 files (about 170,000 characters of Lean) were collected
automatically and became a 7-page paper with 7 lemmas
([examples/erdos1196](examples/erdos1196/erdos1196.pdf)). The referees had two objections to the first
version (two lemmas said more than Lean proves), none to the mathematics of the second. Of its 74
steps, 62 are stated in Lean, 10 are the writer's, 2 cited. The route is that of the write-up in that
repository, which the writer did not see. Checked by the AI that maintains this project, not by a
mathematician.

The same agent test on this paper (`bench/longcheck.py`, 2026-12-22, Haiku, no tools):

| The reader gets | prompt, characters | planted error found | sound paper accepted | exam |
|---|---|---|---|---|
| paper | 15,000 | 7/8 | 3/3 | 17/18 (one sheet unanswered) |
| Lean source | 175,000 | | | 23/24 |
| paper + Lean source | 185,000 | 8/8 | 3/3 | 24/24 |
| paper + agent file | 115,000 | 8/8 | 3/3 | 24/24 |

For proofs of this length the agent file leaves out the source (`lean_files` has the paths and
hashes), so it does the same job here with 40% less to read. The differences between the rows are
one or two answers, and three of the eight planted errors are near copies of others, so this is
weak evidence. Each referee of `paper.py` caught 7 of the 8; both missed the same one, a
normalizing constant inverted in the introduction.

### A proof that builds on other libraries

[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance) (Apache-2.0, Lean 4.37):
Alpöge's disproof of the uniform-constant form of Erdős's unit-distance conjecture, 103 lemmas in 9
files, on top of Mathlib, TauCeti and PrimeNumberTheoremAnd. What a project takes from packages other
than Mathlib (here 11 declarations) is listed with its statement for the writer, the referees, the
appendix and the agent file; what lies below it is covered by the axioms only. Result (2026-12-22,
[examples/unit-distance](examples/unit-distance/unitdistance.pdf)): 9 pages with 9 numbered results besides the main theorem. The referees found no error, and asked for two
constants to match Lean's weaker ones. The library's class number bound, whose proof the writer could
not see, got a short proof of its own from Minkowski's bound. Of 116 steps, 66 are stated in Lean, 41
are the writer's and 9 cited. The AI that maintains this project checked every step by hand and found
no error; no mathematician has read it.

### Does it help an agent do Lean work?

Not measurably. In `bench/taskcheck.py` (2026-12-22) Sonnet, without tools, writes Lean proofs that go
into these two developments, and Lean decides. Five tasks: re-prove a lemma whose proof was removed
(two of them without a helper lemma), or prove a corollary of the main theorem. Four harder ones:
re-prove a key lemma after it and every lemma that only serves it were removed (205 to 573 lines of
Lean). A rejected answer comes back with Lean's messages (2 attempts, 3 for the harder tasks).

| The agent gets | mean material, characters | solved, 5 tasks | solved, 4 harder tasks | at the first attempt |
|---|---|---|---|---|
| Lean source | 168,000 | 5/5 | 3/4 | 7/9 |
| paper + Lean source | 189,000 | 5/5 | 3/4 | 6/9 |
| paper + agent file | 127,000 | 5/5 | 3/4 | 6/9 |

Nobody solved the 573-line one. So the paper added nothing that shows here; the agent file did the
job of the source at three quarters of its length. One run per cell, one model: a small difference
would not be visible. With the bare source the agent gave up on the hardest task because it could not
see the statements of the outside library, which the agent file has. Every task was checked first: Lean
accepts the original proof and rejects an empty one.

## How the step-by-step page works

1. **Extraction** (`LeanPaper.lean`, run with `lake env lean --run` inside the
   target project, so it uses that project's Lean version). It re-elaborates the
   file and records, for each tactic step: its source range, the goals before
   and after it, the library lemmas it names (with their statements and
   docstrings), and, for a step that closes a goal, **which hypotheses the
   proof term actually uses**. One Lean run handles all requested theorems of a file.
2. **Skeleton** (deterministic). The steps become sections and template
   sentences: induction (base case / inductive step), case splits, claims
   (`have`), witnesses (`refine ⟨w, ?_, ?_⟩`, `use`), proof by contradiction,
   and closing steps phrased by *what* they prove and *from which facts*
   ("`n < 2(k+1)` follows from (h) and (hk) by integer arithmetic"), not by
   tactic name. Goals are tracked by identity, so case splits are found with or
   without `·` bullets. The structure of the paper proof is fixed here.
   - A split that substitutes values (`interval_cases n`, `rcases h with rfl | rfl`) is named by the
     substitution ("Case n = 3"), not by the rewritten hypotheses.
   - **Folding**: cases of one split whose proofs are the same Lean text become one section
     ("Cases n = 0, 1, 2, 4: ... in each case"); each case is still named in its header.
     Runs of routine steps (rewriting, unfolding, simplifying) become one sentence.
   - `calc` chains become a chain of relations with one reason per link (a link with a longer
     proof gets its own sub-section); a `conv` block is one sentence ("Rewriting only the
     left-hand side ...").
   - Term-mode proofs get a sentence for the term (`⟨w, ⋯, ⋯⟩` -> "We take w") with each `by`
     block inside it proved in a sub-section; a proof by pattern matching (`| 0 => ... | k + 1 =>`)
     becomes cases on `n = 0`, `n = k + 1`, noting the cases that use the claim for a smaller argument.
3. **Wording** (one LLM call per theorem, Sonnet through `claude -p` by
   default, `--llm-cmd` to change, `--no-llm` to skip). The LLM rewrites each
   template sentence into mathematical English with LaTeX. It is told to keep
   each sentence's content, state lemmas by what they say, and keep the meaning
   of truncating ℕ subtraction/division. It cannot add, drop or reorder steps.
4. **Page**: paper proof on the left (KaTeX), Lean source on the right.
   Clicking a sentence highlights its Lean lines and shows the goal before and
   after. Rewriting/unfolding steps are "routine" and can be hidden.

5. **Faithfulness check** (deterministic, no LLM). Each worded sentence is compared with what
   it was made from: its template's Lean expressions and its step's goals. It must keep the
   variables, the number system of each declared variable, the modulus of a cast into ℤ/nℤ, the
   numbers (and use none the Lean step never mentions), negations, the kind of each relation
   (≤, <, ∣, ≡), and the label of a lemma on the same page that the step uses. Justifications
   ("follows from (h)") may be paraphrased or cited by label; routine steps may be abbreviated.
   The statement is checked against the Lean signature the same way. A miss adds a `check`
   badge with what may be missing.
6. **leanaudit** (`--audit`): its verdict (PASS / REVIEW / MISLEADING / FAIL, with reasons) is
   shown above the proof, and its notes on Lean quirks in the statement (truncating ℕ
   subtraction, `x / 0 = 0`, junk values) are passed to the LLM, which keeps them visible in
   the worded statement.
7. **Review** (a second LLM call per theorem, `--no-review` to skip, `--review-cmd` to change).
   A fresh LLM, told to act as a referee and not shown the wording prompt, gets each worded
   sentence with its template, its Lean source, its goals and the lemmas it uses, and lists the
   sentences that say something else than Lean (a flipped relation, another operation, case,
   quantifier or hypothesis), add a fact or reason Lean does not have, or drop a case or
   conclusion. Each objection becomes a `review` badge with the reason; objections to the
   statement are shown under it. This catches what the symbol check cannot: a wrong claim that
   keeps every symbol.
8. **Fix loop** (`--no-repair` to skip). The sentences the review objects to go back to the
   wording LLM with the objection; it rewrites only those, and the review reads the new wording.
   A sentence the review then accepts gets a green `fixed` badge (the objection and the earlier
   wording are in its notes); an objection that survives keeps its `review` badge.
9. **Proof sketch** (`--no-summary` to skip). The full proof follows Lean step by step, so a long
   proof is long and low-level. A proof of 14 or more sentences gets a sketch above it: the idea
   in one to three sentences, then at most 8 key steps at the level of a paper. Each key step
   names the sentences of the full proof it condenses; clicking it opens the full proof and
   highlights them. A proof of 8 to 13 sentences gets only the idea paragraph. The full proof is
   folded below the sketch, and inside it the proof of each claim is folded behind "▸ proof".
   A second LLM call checks the sketch against the sentences it condenses, and a third reads
   only the theorem and the sketch, as a reader would, and objects to garbled text, undefined
   symbols and unclear steps (`review` badges). If either objects, the sketch is rewritten once
   and checked again.

Badges: `unused` (a claim no later step uses), `check` (the wording may leave out a detail),
`review` (the reviewing LLM objects to the sentence), `fixed` (reworded after such an objection),
`sorry`, `native_decide`, `lean-leftover` (the wording still looks like Lean).

Statement hypotheses the proof never uses are read off the finished declaration's value, so the
check is exact for tactic, term-mode and pattern-matching proofs alike.

Caches: extractions in `PROJECT/.lake/leanpaper/`, LLM answers in `.cache/`.

## Mathlib test (2026-12-13)

On AI-written Mathlib proofs: the final `Main.lean` of the agent attempts in
[Goedel-Prover-V3's validation data](https://huggingface.co/datasets/PrincetonPLI/Goedel-Prover-V3-train)
(DeepSeek-V4.1-Flash, Lean 4.34.0, Mathlib v4.34.0), rebuilt by replaying each
attempt's file writes (`bench/rebuild.py`), run on an Azure VM (`bench/setup.sh`,
`bench/runall.sh`), worded on the dev machine (`--from-json`).

- 16 attempts rebuilt; 8 compile (the others had edits the replay can't follow), covering 6 problems,
  67 declarations, 983 proof sentences. Extraction takes 10–130 s per file.
- Template coverage: all but 2 of 2,080 steps get a specific template (`bench/coverage.py`).
- Wording: 30 Sonnet calls, all answered; no sentence kept Lean notation.
- Unused facts are found on the finished proof term, e.g. a fact passed to `nlinarith` as a hint
  that its certificate did not need, and statement hypotheses no proof step uses.

Bugs the test found and fixed: private and short declaration names, casts printed without their
target type (`↑x` now prints as `(↑x : ZMod 4)`), separator tokens as steps, and false "unused"
flags (state read from a speculative tactic state, hypotheses that `rw … at`/`subst` reintroduce).

### Second round (2026-12-13): faithfulness, folding, calc/term mode, leanaudit

Re-run on the same 8 files (new extractor on Lean 4.34/Mathlib: all extract, no errors) plus 13
core-Lean examples (`examples/Examples/More.lean` adds `calc`, `conv`, term-mode, pattern-matching,
repeated-case and truncated-subtraction proofs).

- **Faithfulness check, measured** (`bench/faithcheck.py`, no LLM calls): every sentence the
  check accepts is corrupted the way a rewording can go wrong, and the corrupted sentence must be
  flagged. On 776 worded sentences:

  | error | wrong sentences | flagged |
  |---|---|---|
  | number system of a variable dropped (`x ∈ ℕ` -> `x`) | 26 | 100% |
  | negation dropped | 54 | 93% |
  | modulus dropped | 12 | 92% |
  | relation changed (≤ <-> <) | 105 | 89% |
  | variable renamed | 329 | 87% |
  | number changed (2 -> 3) | 256 | 59% |

  It flags 15 of the 776 correct sentences (1.9%), mostly real shortenings ("Let p ∈ S₂" for
  "let p ∈ ℝ × ℝ with p ∈ S₂"). Numbers are the weak spot: a changed number that occurs elsewhere
  in the step is not seen. The check does not catch a wrong claim that keeps every symbol.
- **Folding**: 1,087 entries become 977 (18 duplicate cases folded, 42 routine runs merged);
  `interval_cases n` with 5 cases reads "Cases n = 0, 1, 2, 4: ..." and "Case n = 3: ...".
- **Unused statement hypotheses** now come from the declaration's value. This found that the
  earlier report of an unused `hτ` (`fixed_pow`, a pattern-matching proof) was a false positive:
  the old check looked only at the first tactic block. The bench has no unused statement hypothesis.
- **leanaudit** on the bench: 3 REVIEW. Two helper lemmas whose hypotheses no small instance
  satisfies (one assumes `x⁵ + 31 = y²`, which has no solutions: that is the problem's point);
  one statement where `x / 0 = 0` matters. The worded statement of that theorem keeps the
  division note; the LLM added that all divisors are nonzero, which is plausible (a, b, c > 0)
  but is not a Lean step.
- Cost: about 43 Sonnet calls, about 30 min of a D4s_v3 VM (deleted).

### Third round (2026-12-13): LLM review

`bench/reviewcheck.py` reviews the cached wording of the 43 theorems above (13 examples, 30
Mathlib), then plants, in sentences the review accepted, errors that keep every symbol, so the
symbol check sees none of them, and reviews again:

| error planted | planted | review objects | symbol check |
|---|---|---|---|
| reason Lean never gives (", since $x$ is prime") | 24 | 23 | 0 |
| another hypothesis cited ((h1) -> (h2)) | 21 | 21 | 0 |
| inequality flipped (≤ -> ≥, "at most" -> "at least") | 19 | 18 | 0 |
| + <-> - | 19 | 19 | 0 |
| quantifier ("for all" -> "for some") | 15 | 15 | 0 |
| word (even <-> odd, left <-> right, positive <-> negative) | 12 | 11 | 0 |
| all | 110 | 107 | 0 |

Of the 3 misses, one is not an error: "because n is odd" where `n % 2 = 1` is a hypothesis.
The two real misses: "the claim for the larger argument k" (an induction header) and
"the left-hand side is 0" for the right-hand side.

On the unchanged wording, the review objects to 3 of 953 sentences, all in the published pages,
and all three are right: `problem_414270` says "$-1$ is a square ... for the relevant modulus"
(Lean: modulo $x + 2$, and the next step needs it) and "a natural number is a sum of two squares"
(only $x + 2$ is); `fin_val_add_two_cast` writes `↑1 : ℕ` (the value of `1 : Fin n`, 0 when
n = 1) as 1. The symbol check flagged none of them. It accepted the "all divisors are nonzero"
remark of round two, which is true (a, b, c > 0 and the inradius is positive).

The review is not deterministic: in the corrupted runs it raised 3 new objections to sentences
it had accepted before. One is right (`algebra_83132`: "rewriting the right-hand i" where Lean
rewrites the left-hand side), two are pedantic ("by integer arithmetic" for `omega` on ℕ, which
is the template's own phrase).

Cost: 86 Sonnet calls (one review per theorem, one more per corrupted theorem). The review
roughly doubles the LLM cost of a page; its payload is the wording prompt plus the wording.

### Fourth round (2026-12-13): proof sketch, fix loop, a second prover

New test set: [humanfia-lab's PutnamBench solutions](https://huggingface.co/datasets/humanfia-lab/putnambench-solution-preview)
(written by a GPT-5.5 agent; the 12 ungated files). On an Azure VM with Mathlib v4.34.0, 6 build;
the others fail on simp changes since PutnamBench's Lean 4.27.0. With Lean/Mathlib v4.27.0, 3 more
build (A3, A4, B1; the 3 largest were left out to bound the LLM cost). The extractor works on both
versions; leanaudit's `Audit.lean` does not compile on 4.27, so those 3 have no audit. 9 files,
24 theorems.

**Sketch length** (words, a short formula counting about one word), on the 67 theorems:

| full proof | theorems | full proof | sketch |
|---|---|---|---|
| 8–13 sentences (idea only) | 11 | 2,352 | 478 (20%) |
| 14–39 sentences | 17 | 6,548 | 2,742 (42%) |
| 40 sentences or more | 14 | 18,762 | 4,519 (24%) |

E.g. `putnam_1963_a2` (173 sentences, 1,764 words) becomes an idea paragraph and 8 steps (342
words); `putnam_1962_a3` (187 sentences, 3,131 words) becomes 447 words.

**Sketch check**: 215 idea paragraphs and steps, 2 objections, both right. A sketch of
`rational_ineq` claimed a lower bound $(s-2)^2(3-s)$; the bound the proof gets is
$\tfrac34(s-2)^2(3-s)$, so the claim was false. Another called Lemmas 5–7 "integral-type
comparisons", which the proof never says. Both sketches were rewritten and then accepted. The
check is about faithfulness, not style: one sketch step (`putnam_1962_a4_deriv_le_two_on_len_two`,
step 8) has a garbled formula ("$2f'(x)\le 2+2+...$ precisely ...") and was not flagged.

**Fix loop**: the 4 sentences the review objected to (3 in the Goedel files, 1 Putnam) were
reworded; the review accepts all 4 new wordings (e.g. "−1 is a square for the relevant modulus"
now names ℤ/(x+2)ℤ).

**Bugs found**: the 187-entry Putnam A3 proof made a 1.4 MB prompt (every entry carried every
hypothesis); prompts over 300 kB now keep only the hypotheses each entry names or introduces
(276 kB). LLM calls that fail are retried once (2 failed transiently). A model that corrected
itself in the same answer ("Correction: ... the corrected answer is {...}") broke the JSON
parsing; the last answer is now taken. Hypothesis labels like "(heq_of_endpoint)" no longer
trigger `lean-leftover`.

Cost: about 157 Sonnet calls; an Azure D4s_v3 VM for about 50 minutes (deleted).

### Fifth round (2026-12-18): a reader check, and the sketches against human solutions

**Reader check.** The sketch check compares a sketch with the full proof, so it passed the
garbled A4 step. A new call reads only the theorem and the sketch and objects to a garbled part
(malformed formula, broken or repeated sentence, words that say nothing), an undefined symbol, or
a step whose claim cannot be made out; missing detail is not an objection. Its objections go
through the same fix loop.

- Planted (`bench/readcheck.py`): one step corrupted in each of 15 sketches (a formula cut in
  half; a sentence that stops and starts over; a Lean hypothesis name given as a reason). Caught
  15/15, with 4 objections elsewhere in those sketches. The plants are crude.
- On the 45 real sketches: 14 objections in 7 sketches. It catches the A4 step. (The first
  version of the rules gave "precisely" as an example of an empty word, which is the word in that
  step; the rules were made general and it still catches it.) The others: symbols never defined
  (pos, neg and zer; $S$; $d_1,d_2,d_3$; posCount), a "values $1,0,0$-type (Kronecker)" phrase,
  and a step that only says "nonlinear arithmetic with suitable squares and products" (Lean's
  `nlinarith` in words). I read all 14: all fair, some minor. The 7 sketches were rewritten; the
  reader accepts 6 and objects once to the rewritten A3 sketch ($M$ used for a matrix without
  saying so), shown as a badge.

**Against human solutions** (`bench/solutioncheck.py`). Reference: John Scholes's worked
solutions to the nine Putnam problems (Kalva archive; not redistributed here). A judge LLM lists
the reference's key ideas and says where the page conveys each one, rates 1–5 how well a reader
of the statements, sketches and short proofs sees why the result holds, and lists errors.
Control: each page judged against another problem's solution.

| | in a sketch | another route | only in the full proof | absent | explains (1–5) | errors |
|---|---|---|---|---|---|---|
| each page, its own problem | 16 | 11 | 0 | 4 | mean 4.1 (2,3,4,4,4,5,5,5,5) | 0 |
| control: another problem | 0 | 0 | 0 | 31 | mean 1.0 | 9, each "proves another problem" |

No key idea was found only in the folded full proof: when the page uses an idea, its sketch
shows it. The low scores come from the Lean proofs, not the sketches:

- B1 (2/5): the Lean proof cites Mathlib's addition formula for descending Pochhammer
  polynomials, which is the statement itself. The page cannot show why it holds because the
  proof does not; 2 of the 4 "absent" ideas are inside that lemma.
- B3 (3/5): the formalization adds a hypothesis (the point is interior, or the set is closed) and
  leaves out the problem's second question (the counterexample; the 3rd "absent"). The sketch's
  central step "$cv\in S$" is asserted without a reason. The 4th "absent" (A3, the case $k>1$) is
  not needed on the page's route.
- Also noted: proofs under 8 sentences are shown in full and read like Lean traces (A5, Lemma 1);
  the A4 idea says "integrating" where the proof uses the mean value inequality.

Cost: about 96 Sonnet calls (51 reader checks and 12 rewrite-and-check calls while regenerating
the pages, 15 planted, 18 judge and control).

## Status and next steps

- **Readability is not rated by a person yet.** The reader check and the comparison with human
  solutions are LLM judgments on 45 sketches and 9 problems; the reader check is tested only on
  crude plants.
- When a cited library lemma does the whole proof (Putnam B1), the page should say so instead of
  sketching the bookkeeping around it.
- Proofs under 8 sentences are shown in full without a sketch and read like Lean traces.
- The review is an LLM: it misses some errors and varies between runs. Asking twice and
  keeping the union, or asking only about sentences in doubt, would trade cost for recall.
- Planted errors are crude (one at a time, some easy: "since $x$ is prime"). Errors an LLM
  actually makes are subtler; the 4 real ones found so far all came from reviewing real output.
- Numbers: compare where each number occurs, not only whether it occurs.
- A mutation benchmark on the Lean side: plant a wrong step, see whether the prose exposes it.
- `conv` and term-mode proofs are tested only on small core-Lean examples (the bench has one
  `calc` per file at most and one pattern-matching proof).

## Prior work

Massot & Miller's informalizer (template extensions per concept), Hattori et
al. 2025 (tactic-by-tactic LLM translation plus recursive summary), MerLean,
Herald. leanpaper's difference: the structure comes from the elaborated proof
and goal states, the LLM only words fixed steps, and every sentence links to
its Lean step.
