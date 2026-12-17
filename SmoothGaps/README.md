# Odd starts between consecutive 5-smooth numbers

**[Félix Doublet](https://scholar.google.com/citations?user=--3UzosAAAAJ&hl=en)** · Formalization maintainer · 17 December 2026

This is a Lean proof of [Jakub Konieczny’s MathOverflow question 468790](https://mathoverflow.net/questions/468790), listed as [mo-468790 on Left to Solve](https://lefttosolve.com/p/mo-468790). It includes a quantitative strengthening.

For each positive integer $n$, take the largest $2^a3^b5^c\le n$ with nonnegative integer exponents. Count $n$ if that product is odd. Write $P(N)$ for the count below $N$ divided by $N$. For example, $[25,27)$ contributes 25 and 26. The interval starting at 27 contributes separately.

**The exceptional set has natural density zero.** More precisely, put $L=\log_2 N$. For every $\varepsilon>0$ and all sufficiently large $N$,

$$
L^{-1-\varepsilon}\le P(N)\le L^{-1+\varepsilon}.
$$

Equivalently $\log P(N)/\log\log N\to -1$. The proof leaves the leading constant open.

- Read the [three-page note](OddStarts.pdf) or its [LaTeX source](OddStarts.tex). The note links each of the eight statements to its Lean proof.
- Open the [complete Lean 4.35.0-rc2 proof](https://github.com/FelixDou/open-math-agents/tree/1de673924e6de111cb824bc677db077a6cdc549e) or the [mathematical argument](Proof.md).
- Inspect [the main Lean source](ExceptionalGaps.lean), the [enumeration version](scripts/SourceQuestion.lean) and the [proof using simultaneous approximation](upstream/Simultaneous.lean).
- Download the [complete Lean project](SmoothGaps.zip?raw=true) with all 949 period-library modules, build scripts, the source for the note and verification logs.

## Citation

Félix Doublet (2026). *Odd starts between consecutive 5-smooth numbers*. Lean 4 formalization, [GitHub revision 1de6739](https://github.com/FelixDou/open-math-agents/tree/1de673924e6de111cb824bc677db077a6cdc549e). [BibTeX](OddStarts.bib) · [RIS](OddStarts.ris)

The citation identifies the exact Lean project. OpenAI Codex (GPT-6) developed the argument using the sources below, wrote and adapted the Lean proofs, and prepared the text. No independent human review or claim to priority is implied.

## Reproducing the original Lean 4.34.1 release

The ZIP preserves the complete original project, including the [earlier note](ExceptionalGaps.pdf). Extract the ZIP and run the commands below with Git, Bash and a Lean installation managed by elan. Lake fetches Mathlib and its dependencies separately.

```bash
cd SmoothGaps
lake exe cache get
bash verify.sh --all
lake env lean scripts/SourceQuestion.lean
lake env lean --run scripts/ProofAudit.lean
```

The archive SHA-256 is `7ecc1847db5017b209831c1bb20540f301f024d47b2a792fccefaea23c023969`. It records the local verification before publication, including the original state of the open problem.

The original project uses Lean 4.34.1. A separate compatibility patch in the archive targets 4.33.1. All three proof routes were checked locally against the [unchanged reference statement](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/statements/mo-468790.lean). Only its type is used in the comparison checks. The standalone proof has no placeholder. See the [axiom report](verification/audit.txt), the [exact-type test](verification/exact-rate.log), the [fresh kernel replay](verification/fresh-reachable.log) and the [full import replay](verification/fresh-all.log).

## Relation to the project checker

The proof uses the [period approximation theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Proofs/PolynomialApproximation.lean#L225-L229) from OpenAI's Lean library. Its imports fall outside the Left to Solve checker’s current allowlist.

The separate [R3 reduction](lts/reductions/mo-468790.R3.lean) and [R3.H2 proof](lts/proofs/mo-468790.R3.H2.lean) use permitted imports. The arithmetic condition R3.H1 is proved in `SmoothSim.arithmetic` in [Simultaneous.lean](upstream/Simultaneous.lean) with the external theorem. The general density proof and the logarithmic rate have no outstanding mathematical assumptions. Project acceptance of individual files is a separate matter.

## Running the two submitted files together

[Pull request #307701](https://github.com/lefttosolve2/open-math-agents/pull/307701) submits R3 and R3.H2. [The combined proof](review/Submitted.lean#L84-L85) uses these files unchanged together with the arithmetic proof. [Review instructions](review/README.md) and the [kernel replay log](review/lean433.log) show how to verify the result independently on Lean 4.33.1.

[Download the small review package](review.zip?raw=true) alongside the original ZIP. The SHA-256 digest of the review package is `2a0f03793596be71fbc9afabe03e7bedcbed030afe0f0d15779305403a92e28a`.

## Inspect the arithmetic step alone

The [standalone H1 file](h1/mo-468790.R3.H1.lean) proves the exact step goal with one external import. [Reproduction instructions](h1/README.md), [the fresh replay](h1/lean433.log) and [the import-policy diagnostic](h1/lint.json) distinguish verification of the theorem from eligibility for submission. The [small download](h1.zip?raw=true) has SHA-256 `d2591fdd7385b2781a17a24c50f25361dc9f0e01334b1c1a10c02c28c40988ae`.

The [independent Comparator project](https://github.com/FelixDou/open-math-agents/tree/1de673924e6de111cb824bc677db077a6cdc549e) states and proves the original question in two equivalent forms, together with the two-sided rate.

## Attribution

[Félix Doublet](https://github.com/FelixDou) maintains the project. The formal statement is by [MMexicann](https://github.com/MMexicann). The elementary counting and pigeonhole lemmas build on [TheUnicat’s R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/reductions/mo-468790.R2.lean). The geometric step specializes [OpenAI’s transference argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean). See the [license](LICENSE), [notices](NOTICE) and [exact Git source identifiers](verification/origins.json).
