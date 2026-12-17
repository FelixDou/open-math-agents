import PrimeLogs
import OMAReductions.R_mo_468790_R2

/-!
From an eventual minimum over boxes to the two global lower bounds in R2.
The number D chosen below is fixed, independent of a, b and c.
-/

namespace SmoothGap
open Filter

theorem uniform_bound
    (h : ∀ᶠ H : ℝ in atTop, ∀ x : Fin 3 → ℤ,
      (∑ i, (x i : ℝ) * ![Real.log 2, Real.log 3, Real.log 5] i) ≠ 0 →
      ‖x‖ ≤ H → H ^ (-(21 / 10 : ℝ)) ≤
        |∑ i, (x i : ℝ) * ![Real.log 2, Real.log 3, Real.log 5] i|) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      C ≤ |a * Real.log 2 + b * Real.log 3 + c * Real.log 5| *
        ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10) := by
  -- The minimum estimate need only hold from the threshold onwards, so choose that threshold explicitly.
  obtain ⟨A, hA⟩ := eventually_atTop.mp h
  let D := max A 1
  have hd : 1 ≤ D := le_max_right _ _
  have hd0 : 0 < D := lt_of_lt_of_le zero_lt_one hd
  refine ⟨D ^ (-(21 / 10 : ℝ)), by positivity, ?_⟩
  intro a b c hn
  let T : ℝ := ((max |a| (max |b| |c|) : ℤ) : ℝ)
  have ht : 1 ≤ T := by
    have hh : (0 : ℤ) < max |a| (max |b| |c|) := by
      simpa only [lt_max_iff, abs_pos] using hn
    dsimp [T]
    exact_mod_cast (show (1 : ℤ) ≤ max |a| (max |b| |c|) by omega)
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  have hne : a * Real.log 2 + b * Real.log 3 + c * Real.log 5 ≠ 0 := by
    intro he
    obtain ⟨rfl,rfl,rfl⟩ := log_zero a b c he
    simp at hn
  have hsum : (∑ i, (![a,b,c] i : ℝ) * ![Real.log 2, Real.log 3, Real.log 5] i) =
      a * Real.log 2 + b * Real.log 3 + c * Real.log 5 := by
    simp [Fin.sum_univ_three]
  have hx : ‖(![a,b,c] : Fin 3 → ℤ)‖ ≤ T := by
    rw [pi_norm_le_iff_of_nonneg ht0.le]
    intro i
    simp only [Int.norm_eq_abs, T, Int.cast_max, Int.cast_abs]
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hle := hA (D*T)
    (le_trans (le_max_left A 1) (le_mul_of_one_le_right hd0.le ht))
    ![a,b,c] (by rw [hsum]; exact hne) (hx.trans (le_mul_of_one_le_left ht0.le hd))
  rw [hsum, Real.mul_rpow hd0.le ht0.le, Real.rpow_neg ht0.le,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hle
  exact hle

end SmoothGap
