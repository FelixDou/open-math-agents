# Local verification of the eight theorems

These checks cover the [complete source snapshot](https://github.com/FelixDou/open-math-agents/tree/813c2f66f6e28fd25afe574ef6064f0c6225f6c6) on 17 December 2026. The only change in this commit is this verification note.

| Check | Observed result |
| --- | --- |
| Lean 4.35.0-rc2 build | The Challenge, the Solution and all 949 imported OpenAI modules compiled. Mathlib and its eight dependencies matched the manifest. |
| Source inspection | All 952 Lean files passed the module and length checks. The Challenge imports only Mathlib. The Solution has no dependency on the Challenge. |
| Axiom inspection | Each of the eight solution theorems depends only on `propext`, `Classical.choice` and `Quot.sound`. |
| Comparator | The Lean kernel accepted the Solution against the Challenge. Using the unproved Challenge itself as a candidate solution instead triggered an illegal `sorryAx` error. |
| Independent kernels | Both `con-ron` and `con-leche` accepted all 131,511 declarations in the same Solution export with `--jobs=2 --verified`. |
| Statement preview | Verso produced HTML. The core notation audit and the Palomar sanitizer identified all eight declarations. |

## Environment and limits

The checks used Apple silicon and macOS. The [Palomar verification scripts](https://github.com/PalomarRegistry/PalomarSubmission/tree/371b10270cd842146ac1d535cfa756092da526ff) supplied the source checks, export targets, core notation audit and HTML sanitizer. The independent checkers came from the [macOS build of Lean 4.37.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc2), at the release revision selected for this toolchain. The statement used [Verso 4.35.0-rc2](https://github.com/leanprover/verso/tree/9f8096e40b31715b1d8d5997f15a0bd832f7e37d).

Comparator consumed separate, previously generated exports. Its own Linux namespace sandbox was unavailable on macOS. This is a local check and makes no claim about the outcome of a hosted Linux run, registration, independent human review or priority.

## Reproduction

Start with the [build instructions](README.md#build-and-verify). The [configuration](comparator.json) selects the eight declarations. To inspect the axioms after the build, put the following in a temporary Lean file and run `lake env lean` on it.

```lean
import Solution

#print axioms SourceQuestion.products_eq
#print axioms SourceQuestion.enumerated
#print axioms SourceQuestion.intervals_match
#print axioms SourceQuestion.shift
#print axioms SourceQuestion.density_zero
#print axioms OMA.S_mo_468790.main
#print axioms SmoothGap.rate
#print axioms SmoothGap.log_ratio_natural
```

Both independent kernel replays used the same uncompressed Lean export. The [target selection](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/scripts/verify_submission.py#L5615) includes the primitive declarations required by the checkers. The digests below identify this run. Different toolchains or export ordering can change them.

| Local export | SHA-256 |
| --- | --- |
| Challenge | `447e1c878309b1504f5ba67eec1ff17b94e9441113e13662b594c97573f45bad` |
| Solution | `afe39fd00e41a7c5b89501f909ab76a658ad170f29891fcdd65771ae02d8a487` |
