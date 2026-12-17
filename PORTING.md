# Source revisions and changes

## The mathematical argument

[The original Lean 4.34.1 release](https://github.com/FelixDou/open-math-agents/tree/a516f8cb37bf8036806ffbd171706435b6d52971/SmoothGaps) provides the direct proof and the increasing-enumeration formulation. The new [Solution](Solution.lean) combines those two files in one public module. The final alias used by the old checker and the interactive axiom-printing commands are omitted. The [Challenge](Challenge.lean) states the eight results in a second module. Its only explicit import is Mathlib.

The definitions using Mathlib smooth numbers and the goal are based on [MMexicann's statement](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/statements/mo-468790.lean). The elementary lemmas in `SmoothGap.Basic` adapt [TheUnicat's R2](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/reductions/mo-468790.R2.lean).

## The period library

The source snapshot is OpenAI's [openai/math at d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory). Directory `vendor/OAI` corresponds to `lean/OAI` there. It contains 948 files from the Transcendence subtree (Git tree `d0430057221fecb2a881c5e28dc7a25bb62680f3`) and `NumberTheory/Approximation/Weak.lean` (Git blob `e05541ebb15ab16a2ecfef4fe72b2faf27e953e3`). The small new file `vendor/OAI.lean` groups the entry points for Lake.

The project uses Lean 4.35.0-rc2 with [Mathlib 06535612](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55). The complete dependency revisions are in the [manifest](lake-manifest.json).

946 of the 949 imported files are byte-identical to the original source. The compatibility edits are listed below.

- [Arith/Place/Defs.lean](vendor/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean) — Remove two local uses of the old conversion from finite generation as an additive group to finite generation as an additive monoid. Instance inference in this Mathlib supplies what the proofs of `FinPlace.e_pos` and `FinPlace.f_pos` need.
- [Arith/Place/Value.lean](vendor/OAI/NumberTheory/Transcendence/Arith/Place/Value.lean) — Apply WithZero.log_exp directly in the proof evaluating the normalized absolute value of an exponential.
- [Curves/RCost/Height.lean](vendor/OAI/NumberTheory/Transcendence/Curves/RCost/Height.lean) — Raise the local typeclass search heartbeat limit for edge_cost, image_cost and along in the Joint namespace. The statements and proof terms in the source are unchanged.

[The machine-readable provenance record](origins.json) contains the original Git identifiers and the old and new SHA-256 digests for the changed files.
