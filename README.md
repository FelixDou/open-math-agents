# Odd starts between consecutive 5-smooth numbers

**The exceptional integers have density zero.** Arrange the positive integers of the form $2^a 3^b 5^c$, with $a,b,c$ nonnegative integers, in increasing order. Each positive integer belongs to a unique interval from a term up to, but excluding, the next term. We select the intervals with an odd first term. For instance, $[25,27)$ contributes 25 and 26. The integer 27 enters separately since it starts another selected interval.

[Jakub Konieczny asked whether these intervals have density zero](https://mathoverflow.net/questions/468790). We prove the density assertion and determine its logarithmic exponent.

Let $P(N)$ be the number of selected integers in $[0,N)$ divided by $N$. Set $L=\log_2 N$. For every real $\varepsilon>0$ and every sufficiently large integer $N$,

$$
 L^{-1-\varepsilon}\le P(N)\le L^{-1+\varepsilon}.
$$

In particular, $\log P(N)/\log\log N\to-1$. This statement leaves the leading constant and an effective threshold open.

- [Read the argument](Proof.md).
- [Check the mathematical statements](Challenge.lean) or [read the complete Lean proof](Solution.lean).
- [Inspect the source revisions and compatibility changes](PORTING.md).
- [See the comparison targets](comparator.json) and [formalization metadata](formalization.yaml).

## Why the parity of the first term matters

For $X$ large, roughly $(\log X)^2$ smooth numbers lie in $[X,2X)$, of which only about $\log X$ are odd. A random *integer* in that range samples a gap in proportion to its length. Even when only a small fraction of the gaps start at odd numbers, those gaps might carry much of the total length. The theorem controls this length bias. It gives the power of the logarithm in the resulting density along the full sequence of cutoffs.

This distinction also arises in the study of automatic sequences. In [Konieczny’s 2024 paper, p. 257](https://doi.org/10.4064/aa230619-26-4), a more general construction depends on intervals between numbers supported on a finite set of primes. A prime missing from either endpoint can make an interval exceptional there. The [MathOverflow question](https://mathoverflow.net/questions/468790) singles out the prime 2 at the left endpoint for the set $\{2,3,5\}$. Our claims concern precisely this event. We leave the general finite-prime assertion and the automaticity of the resulting sequences outside the scope of this formalization.

## What the proof needs

Unique factorization makes $\log 2,\log 3,\log 5$ linearly independent over the rationals. The [independent-list theorem](vendor/OAI/NumberTheory/Transcendence/Proofs/PolynomialApproximation.lean#L225-L229) for real curve periods controls how close a nonzero integer linear combination can be to zero. The formal proof includes that theorem and all of its non-Mathlib dependencies. We apply it in two directions.

1. For the lower bound, take odd starts of comparable size with distinct powers of 5. Separation bounds each gap below, and consecutiveness makes the intervals disjoint.
2. For the upper bound, repeated rounding at successively finer scales produces a 5-smooth number just above any sufficiently large target. A geometric sum over odd starts translates this into a bound on their total contribution.

## What Comparator checks

The [Challenge](Challenge.lean) imports Mathlib alone. Its definitions are explicit, and each theorem is a goal with a deliberate hole. The [Solution](Solution.lean) is compiled separately. It proves the following eight declarations unconditionally. The case $N=0$ has no effect on any limit. The comparison allows only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Claim |
| --- | --- |
| `SourceQuestion.products_eq` | The products are precisely the positive integers whose prime factors are strictly below 6. This includes 1. |
| `SourceQuestion.enumerated` | A strictly increasing enumeration by the natural numbers exists. |
| `SourceQuestion.intervals_match` | Every such enumeration selects exactly the set defined by consecutive smooth numbers and an odd lower endpoint. |
| `SourceQuestion.shift` | For $N>0$, counting in $[1,N]$ gives proportion $P(N+1)(1+1/N)$. Zero is never selected. |
| `SourceQuestion.density_zero` | For every strictly increasing enumeration, the selected proportion among the first $N$ positive integers tends to zero. |
| `OMA.S_mo_468790.main` | The proportion $P(N)$ in the Left to Solve formulation tends to zero. |
| `SmoothGap.rate` | Both displayed inequalities hold eventually for every positive $\varepsilon$. |
| `SmoothGap.log_ratio_natural` | The quotient of natural logarithms has limit $-1$. |

## Build and verify

Use Git, elan and a machine with sufficient disk space for the pinned Lean release and Mathlib cache. Run these commands at the repository root.

```bash
lake exe cache get
lake build
```

On Linux with bubblewrap and user namespaces available, run the bundled comparator.

```bash
lake comparator --config comparator.json
```

The build issues eight expected placeholder warnings for `Challenge.lean`. Comparator checks the solution against the challenge after an independent export of each one. The full period library takes substantially longer to compile than the statement. The package has no local-path dependencies.

## Sources and review

The [earlier snapshot](https://github.com/FelixDou/open-math-agents/tree/a516f8cb37bf8036806ffbd171706435b6d52971/SmoothGaps) includes three proof routes, a [three-page note](https://github.com/FelixDou/open-math-agents/blob/a516f8cb37bf8036806ffbd171706435b6d52971/SmoothGaps/ExceptionalGaps.pdf) and Lean 4.34.1 verification logs. This project combines the direct quantitative proof with a formal translation to the enumeration in the original question.

The formal definitions and density goal follow [MMexicann’s statement](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/statements/mo-468790.lean). The proof adapts elementary counting and pigeonhole lemmas from [TheUnicat’s R2](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/reductions/mo-468790.R2.lean). The deep approximation input is from [OpenAI’s Lean library](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory). The iteration and matching lower bound extend the density question to the exponent above. This submission formalizes the argument in our earlier GitHub note and ports the accompanying Lean proof. A [separate pull request](https://github.com/lefttosolve2/open-math-agents/pull/307701) concerns a different reduction of the same problem.

[Félix Doublet](https://scholar.google.com/citations?user=--3UzosAAAAJ&hl=en) is the project owner and responsible maintainer (GitHub [@FelixDou](https://github.com/FelixDou)). Codex (GPT-6) developed the argument, wrote and adapted Lean proofs, ran local checks and prepared the text. No independent human review or priority determination is claimed. See the [Apache 2.0 license](LICENSE) and [notices](NOTICE).
