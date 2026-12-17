import GeometryH2

/-!
# The exact arithmetic condition for the uniform covering argument

This equivalence is about the intermediate signed covering property.
It does not assert a converse for the original density question.
The necessity argument applies to an arbitrary pair of real numbers.
-/

namespace SmoothCriterion

open Filter

def Covers (x y : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∀ t : ℝ,
    ∃ a b c : ℤ, |(b:ℝ)| ≤ X ∧ |(c:ℝ)| ≤ X ∧
      |t - (a + b * x + c * y)| ≤ η / X

/-- A simultaneous approximation would obstruct covering the target 1/(2q). -/
theorem necessary {x y : ℝ} (h : Covers x y) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ Q : ℝ in atTop, ∀ q p r : ℤ, q ≠ 0 → |(q:ℝ)| ≤ Q →
      C / Q ≤ max |q * x - p| |q * y - r| := by
  have ht : Tendsto (fun Q : ℝ => Q / (8*C)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  filter_upwards [ht.eventually (h (1 / (64*C)) (by positivity)), eventually_gt_atTop 0]
    with Q hcov hQ
  intro q p r hn hq
  have hn' : (q : ℝ) ≠ 0 := by exact_mod_cast hn
  by_contra! hbad
  let t := (1:ℝ) / 2 / q
  obtain ⟨a,b,c,hb,hc,hr⟩ := hcov t
  have he : |q * (t - (a + b*x + c*y))| ≤ 1/8 := by
    rw [abs_mul]
    calc
      _ ≤ Q * (1 / (64*C) / (Q / (8*C))) := mul_le_mul hq hr (abs_nonneg _) hQ.le
      _ = 1/8 := by field_simp; norm_num
  have haux (j : ℤ) (d : ℝ) (hj : |(j:ℝ)| ≤ Q / (8*C)) (hd : |d| ≤ C / Q) :
      |j * d| ≤ 1/8 := by
    rw [abs_mul]
    calc
      _ ≤ Q / (8*C) * (C / Q) := mul_le_mul hj hd (abs_nonneg _) (by positivity)
      _ = 1/8 := by field_simp
  have hp := haux b _ hb (le_trans (le_max_left _ _) hbad.le)
  have hs := haux c _ hc (le_trans (le_max_right _ _) hbad.le)
  let k : ℤ := q*a + b*p + c*r
  have heq : (1:ℝ)/2 - k = q * (t - (a + b*x + c*y)) + b*(q*x-p) + c*(q*y-r) := by
    have ht' : (q:ℝ)*t = 1/2 := by dsimp [t]; field_simp
    dsimp [k]
    push_cast
    linear_combination -ht'
  have hnear : |(1:ℝ)/2 - k| ≤ 3/8 := by
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_add_le ((q:ℝ) * (t - (a + b*x + c*y))) (b*(q*x-p))]
  rw [abs_le] at hnear
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    linarith
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
    linarith

theorem criterion :
    OMA.R_mo_468790_R3.H1 ↔ Covers (Real.logb 2 3) (Real.logb 2 5) := by
  exact ⟨fun h => OMA.R_mo_468790_R3.cover h OMA.solution, necessary⟩

/-- On the restricted toolchain, H1 alone suffices for the exact target. -/
theorem conditional : OMA.R_mo_468790_R3.H1 → type_of% @OMA.S_mo_468790.main := by
  intro h
  exact OMA.R_mo_468790_R3.main h OMA.solution

end SmoothCriterion

#print axioms SmoothCriterion.criterion
#print axioms SmoothCriterion.conditional
