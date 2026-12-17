# Checking the complete proof with the two submitted files

[Pull request #307701](https://github.com/lefttosolve2/open-math-agents/pull/307701) contains the reduction R3 and the geometric step R3.H2. The short [combined proof](Submitted.lean) uses those files unchanged. It proves the arithmetic step R3.H1 with the external period theorem and then applies R3 to H1 and H2. This is a separate Lean check. The external library falls outside [Left to Solve’s normal import rules](https://lefttosolve.com/join.txt).

| Declaration | Source |
| --- | --- |
| `OMA.S_mo_468790.main` | [Original goal](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/statements/mo-468790.lean). Only its type is used. |
| `OMA.R_mo_468790_R3.main` | [Submitted reduction](https://github.com/FelixDou/open-math-agents/blob/45ea704c631758a7e05a88d44e125da82cce1af0/reductions/mo-468790.R3.lean) |
| `OMA.solution` | [Submitted proof of H2](https://github.com/FelixDou/open-math-agents/blob/45ea704c631758a7e05a88d44e125da82cce1af0/proofs/mo-468790.R3.H2.lean) |
| `SmoothSim.arithmetic` | [Proof of H1](Submitted.lean#L55-L82) using [OpenAI’s period theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Proofs/PolynomialApproximation.lean#L225-L229) |
| `SmoothSim.published` | [Application of R3](Submitted.lean#L84-L85) to the two proofs |

## Reproduce on Lean 4.33.1

Start in an empty directory with Bash, elan, Git, patch, unzip and a SHA-256 command available. The build needs several GB for Lean and Mathlib. Download [the original project](../SmoothGaps.zip?raw=true) and [the small verification package](../review.zip?raw=true) to that directory. Run the following commands there.

```bash
unzip SmoothGaps.zip
unzip review.zip
bash SmoothGaps/compat/lean433/prepare.sh
cd SmoothGaps/.lake/lean433
lake exe cache get
lake build +OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation +OAI.NumberTheory.Transcendence.Curves.PeriodBasic
lake env bash ../../../review/verify.sh
```

The preparation script checks the backported period sources. [The verification script](verify.sh) checks [the input hashes](inputs.sha256), compares the arithmetic argument with the original source, and compiles each submitted file in a separate module. The original goal intentionally produces a placeholder warning. The submitted proofs do not depend on its value.

[The audit](Audit.lean) starts at `SmoothSim.published` alone. It checks the conclusion against the original type, requires both pull request files and the arithmetic theorem in the dependency graph, and rejects any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. It then replays the reachable declarations in a fresh Lean kernel.

A successful run ends with `Verified the full theorem with both files from PR 307701.`

## Local result

The [Lean 4.33.1 log](lean433.log) records a successful replay of 132,182 declarations, including 17,160 with names under `OAI`. The period modules were rebuilt from the GitHub ZIP with Lean 4.33.1 and the pinned Mathlib cache. A temporary build path was removed from the placeholder warning. This records a local check and makes no claim about the project’s decision.
