module

public import Mathlib

@[expose] public section

/-!
# Consecutive 5-smooth numbers and odd starting points

This is Jakub Konieczny's question on MathOverflow (468790), with a
quantitative extension. The question uses an increasing enumeration.
The equivalent set formulation uses Mathlib's strict prime bound.

For example, [25,27) contributes 25 and 26. The integer 27 is counted
separately because it begins another interval with an odd starting point.
-/

namespace OMA.S_mo_468790

/-- The union of intervals between consecutive 5-smooth integers with odd lower endpoint.
Mathlib's smooth-number bound is strict, so the bound 6 includes the prime 5. -/
def exceptional : Set ℕ :=
  {n | ∃ lo hi : ℕ, lo ∈ Nat.smoothNumbers 6 ∧ hi ∈ Nat.smoothNumbers 6 ∧
    Odd lo ∧ n ∈ Set.Ico lo hi ∧
    ∀ m ∈ Nat.smoothNumbers 6, m ∉ Set.Ioo lo hi}

/-- The proportion of integers in the range `[0, N)` in the exceptional intervals. -/
noncomputable def exceptionalProportion (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter (· ∈ exceptional)).card : ℝ) / N

end OMA.S_mo_468790

open Filter OMA.S_mo_468790
open scoped Classical

namespace SourceQuestion

/-- All products of powers of 2, 3 and 5 with nonnegative integer exponents, including 1. -/
def products : Set ℕ :=
  {m | ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c}

/-- The integers in consecutive half-open intervals whose first term is odd. -/
def windows (s : ℕ → ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, Odd (s k) ∧ s k ≤ n ∧ n < s (k+1)}

/-- Fraction of the first `N` positive integers in the chosen intervals. -/
noncomputable def proportion (s : ℕ → ℕ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter (· ∈ windows s)).card : ℝ) / N

/-- The product description agrees with Mathlib's prime factor condition. -/
theorem products_eq : products = Nat.smoothNumbers 6 := by
  sorry

/-- A strictly increasing enumeration of these products exists. -/
theorem enumerated : ∃ s : ℕ → ℕ, StrictMono s ∧ Set.range s = products := by
  sorry

/-- Consecutive indices give precisely the selected half-open gaps. -/
theorem intervals_match {s : ℕ → ℕ} (hs : StrictMono s) (hr : Set.range s = products) :
    windows s = exceptional := by
  sorry

/-- Changing from [0,N) to [1,N] shifts the count by one endpoint. -/
theorem shift {s : ℕ → ℕ} (hs : StrictMono s) (hr : Set.range s = products)
    (N : ℕ) (hN : 0 < N) :
    proportion s N = exceptionalProportion (N+1) * (1 + 1 / (N:ℝ)) := by
  sorry

/-- The density is zero for every strictly increasing enumeration of the products. -/
theorem density_zero (s : ℕ → ℕ) (hs : StrictMono s) (hr : Set.range s = products) :
    Tendsto (proportion s) atTop (nhds 0) := by
  sorry

end SourceQuestion

/-- The same density assertion using all integers in [0,N). -/
theorem OMA.S_mo_468790.main : Tendsto exceptionalProportion atTop (nhds 0) := by
  sorry

/-- The fraction lies between the indicated powers of log base two for all sufficiently large N. -/
theorem SmoothGap.rate (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.logb 2 N ^ (-1 - ε) ≤ exceptionalProportion N ∧
      exceptionalProportion N ≤ Real.logb 2 N ^ (-1 + ε) := by
  sorry

/-- Its limiting exponent relative to the natural logarithm is minus one. -/
theorem SmoothGap.log_ratio_natural :
    Tendsto (fun N : ℕ => Real.log (exceptionalProportion N) / Real.log (Real.log N))
      atTop (nhds (-1)) := by
  sorry
