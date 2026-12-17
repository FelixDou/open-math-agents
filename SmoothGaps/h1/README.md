# Checking the arithmetic step R3.H1 by itself

The [step file](mo-468790.R3.H1.lean) proves `OMA.solution : OMA.R_mo_468790_R3.H1` on Lean 4.33.1. The [reduction](https://github.com/FelixDou/open-math-agents/blob/45ea704c631758a7e05a88d44e125da82cce1af0/reductions/mo-468790.R3.lean#L17-L20) states the exact hypothesis. The [full proof using both submitted files](https://github.com/FelixDou/open-math-agents/tree/7485e0a2524ebb0452917ca35bf67392639381c1/SmoothGaps/review) checks the application of this argument to the original question.

**This is a separate review artifact.** It is outside [pull request #307701](https://github.com/lefttosolve2/open-math-agents/pull/307701). A local run of [the project linter](https://github.com/lefttosolve2/open-math-agents/blob/57c7fc7c864c19744ea390220b86eae07d2aaa29/tools/lint.py#L897-L904) reported [one error](lint.json). The import of `OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation` is outside its Mathlib allowlist. The file is 5,641 bytes, but the complete period theorem is required to check it. A separate external build is necessary.

## The argument

Unique factorization makes 1, log₂ 3 and log₂ 5 rationally independent. Both logarithm ratios are real periods. The [simultaneous approximation theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Proofs/PolynomialApproximation.lean#L225-L229) implies that for all sufficiently large real Q, all nonzero integers q of absolute value at most Q, and all integers p and r, the larger of |q log₂ 3 − p| and |q log₂ 5 − r| is at least $Q^{-3/4}$. This dominates C/Q for any fixed C once Q is large. Negating q, p and r together covers negative q.

## Reproduce

Download [SmoothGaps.zip](https://github.com/FelixDou/open-math-agents/raw/a516f8cb37bf8036806ffbd171706435b6d52971/SmoothGaps/SmoothGaps.zip) and [h1.zip](../h1.zip?raw=true) into a new directory. Use Git, elan, Bash, patch, unzip and a SHA-256 utility. The main archive contains the period library and its checked compatibility changes.

```bash
unzip SmoothGaps.zip
unzip h1.zip
bash SmoothGaps/compat/lean433/prepare.sh
cd SmoothGaps/.lake/lean433
lake exe cache get
lake build +OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
lake env bash ../../../h1/verify.sh
```

The [verification script](verify.sh) checks the input hashes, compiles the original statement, the unchanged reduction and the step in isolation, and prints the axioms. The reference statement contains the expected placeholder. The [audit](Replay.lean) starts from the arithmetic proof, rejects dependencies on the placeholder and other axioms, confirms the exact step type, and replays its dependencies in an empty environment.

The [local log](lean433.log) records 131,869 declarations, including 17,160 with names under `OAI`. The three used axioms are `propext`, `Classical.choice` and `Quot.sound`. The final line reads `Verified the exact arithmetic step in a fresh kernel.`

Prepared for FelixDou with OpenAI Codex (GPT-6) under Apache 2.0. The mathematical development and formalization are agent-generated. The [source and attribution details](https://github.com/FelixDou/open-math-agents/blob/a516f8cb37bf8036806ffbd171706435b6d52971/SmoothGaps/NOTICE) apply here as well.
