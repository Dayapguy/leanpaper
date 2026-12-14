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

## How it works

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
   A second LLM call checks the sketch against the sentences it condenses (`review` badges);
   if it objects, the sketch is rewritten once and checked again.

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

## Status and next steps

- **Readability is not measured by a reader yet.** The numbers above are lengths. Whether the
  sketches let a mathematician understand the proof, and whether the folded full proof is still
  usable, needs a human rating.
- The sketch check tests faithfulness, not readability (the garbled step above passed).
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
