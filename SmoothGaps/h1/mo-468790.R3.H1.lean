import OMAReductions.R_mo_468790_R3
import Mathlib
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation

-- External-library proof of the exact arithmetic step for mo-468790.R3.
-- The current Left to Solve import policy excludes the OAI dependency.
-- Source: https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory
-- Adapted from the proofs of PrimeLogs and Simultaneous in the earlier release.
-- Source: https://github.com/FelixDou/open-math-agents/tree/a516f8cb37bf8036806ffbd171706435b6d52971/SmoothGaps/upstream

namespace SmoothGap

/-- Unique factorization keeps the three exponents even when some are zero. -/
lemma recover (i j k : ℕ) :
    let v := (2^i * 3^j * 5^k : ℕ).factorization
    (v 2, v 3, v 5) = (i,j,k) := by
  dsimp
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      (show Nat.Prime 5 by decide).factorization_pow]
  norm_num [Finsupp.single_apply]

lemma log_value (i j k : ℕ) :
    Real.log ((2^i * 3^j * 5^k : ℕ) : ℝ) =
    i * Real.log 2 + j * Real.log 3 + k * Real.log 5 := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]

/-- Split each signed exponent into its positive and negative parts. -/
lemma log_zero (a b c : ℤ)
    (h : a * Real.log 2 + b * Real.log 3 + c * Real.log 5 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have split (n : ℤ) :
      (n.toNat : ℝ) - ((-n).toNat : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg n
  have he : (2^a.toNat * 3^b.toNat * 5^c.toNat : ℕ) =
      2^(-a).toNat * 3^(-b).toNat * 5^(-c).toNat := by
    apply Nat.cast_injective (R := ℝ)
    apply Real.log_injOn_pos (by simp only [Set.mem_Ioi]; positivity)
      (by simp only [Set.mem_Ioi]; positivity)
    rw [log_value, log_value]
    linear_combination h + Real.log 2 * split a + Real.log 3 * split b + Real.log 5 * split c
  have hu := recover a.toNat b.toNat c.toNat
  rw [he] at hu
  have hu := (recover (-a).toNat (-b).toNat (-c).toNat).symm.trans hu
  simp only [Prod.mk.injEq] at hu
  omega

end SmoothGap

open Filter OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.CurvePeriods
namespace SmoothSim

noncomputable def pair : Fin 2 → ℝ := ![Real.logb 2 3, Real.logb 2 5]

lemma independent : LinearIndependent ℚ (fun i : Option (Fin 2) => i.elim (1:ℝ) pair) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  have he : (x none : ℝ) + x (some 0) * Real.logb 2 3 + x (some 1) * Real.logb 2 5 = 0 := by
    simpa [Fintype.sum_option, Fin.sum_univ_two, pair, zsmul_eq_mul, add_assoc] using hx
  have hlog : Real.log 2 ≠ 0 := by positivity
  have hv : x none * Real.log 2 + x (some 0) * Real.log 3 + x (some 1) * Real.log 5 = 0 := by
    simp only [Real.logb] at he
    field_simp at he
    linarith
  obtain ⟨h₀,h₁,h₂⟩ := SmoothGap.log_zero _ _ _ hv
  cases i with
  | none => exact h₀
  | some i => fin_cases i; exact h₁; exact h₂

lemma log_period (p : ℕ) (hp : 0 < p) : Real.log p ∈ PeriodReal := by
  apply mem_periodReal.mpr
  apply Curves.log_mem_periodField
  rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hp), Complex.ofReal_natCast]
  exact natCast_mem qbar p

lemma members (i : Fin 2) : pair i ∈ PeriodReal := by
  have h (p : ℕ) (hp : 0 < p) : Real.logb 2 p ∈ PeriodReal := by
    have h2 : Real.log 2 ∈ PeriodReal := by simpa using log_period 2 (by decide)
    exact div_mem (log_period p hp) h2
  fin_cases i
  · simpa [pair] using h 3 (by decide)
  · simpa [pair] using h 5 (by decide)

theorem simultaneous : Approx.Simultaneous pair (1/2) := by
  have lists : Approx.ListLaw PeriodReal := Approx.PeriodLists.assembled
  have rank : Approx.rationalRank (fun i : Option (Fin 2) => i.elim (1:ℝ) pair) = 2+1 := by
    rw [Approx.rationalRank, finrank_span_eq_card independent, Fintype.card_option, Fintype.card_fin]
  simpa using lists.simultaneous pair members 2 (by decide) rank

theorem arithmetic : OMA.R_mo_468790_R3.H1 := by
  intro C hC
  have hs := simultaneous.minResult.asymptotic (1/4) (by norm_num)
  filter_upwards [hs, (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
      (eventually_ge_atTop C), eventually_gt_atTop 0] with Q hmin hc hQ
  have he : C / Q ≤ Q ^ (-(1/2:ℝ) - 1/4) := by
    rw [div_le_iff₀ hQ]
    calc
      C ≤ Q ^ (1/4:ℝ) := hc
      _ = Q ^ (-(1/2:ℝ) - 1/4) * Q := by
        conv_lhs => rw [show (1/4:ℝ) = -(1/2) - 1/4 + 1 by norm_num]
        rw [Real.rpow_add hQ, Real.rpow_one]
  have pos (q p r : ℤ) (hq : 1 ≤ q) (h : (q:ℝ) ≤ Q) :
      C / Q ≤ max |q * Real.logb 2 3 - p| |q * Real.logb 2 5 - r| := by
    have hm := (simultaneous.least q).2 (Set.mem_range_self (![p,r] : Fin 2 → ℤ))
    refine (he.trans (hmin.1 q hq h)).trans (hm.trans ?_)
    rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  intro q p r hq hsize
  rcases lt_or_gt_of_ne hq with hn | hp
  · have h := pos (-q) (-p) (-r) (by omega)
      (by rw [Int.cast_neg]; linarith [(abs_le.mp hsize).1])
    simpa only [Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm] using h
  · exact pos q p r (by omega) ((le_abs_self _).trans hsize)

end SmoothSim

theorem OMA.solution : OMA.R_mo_468790_R3.H1 := by
  exact SmoothSim.arithmetic
