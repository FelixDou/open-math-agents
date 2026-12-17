import Mathlib

/-!
The coefficient vector used for MO 468790. All results in this file use Mathlib alone.
-/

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

lemma independent :
    LinearIndependent ℚ ![Real.log 2, Real.log 3, Real.log 5] := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, zsmul_eq_mul] at hx
  obtain ⟨ha,hb,hc⟩ := log_zero (x 0) (x 1) (x 2) hx
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

end SmoothGap
