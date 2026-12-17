import PrimeLogs
import OMAReductions.R_mo_468790_R3
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference

/-!
# A direct application of the simultaneous form of the period theorem

The argument in this file uses no gap estimate and no covering lemma.
It supplies the arithmetic hypothesis of the alternative reduction directly.
-/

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

theorem geometry : OMA.R_mo_468790_R3.H2 := by
  intro Γ x h
  obtain ⟨z,hz,hd⟩ := Arith.TransferLaws.assemblyStep.real Γ x 9 (by norm_num)
    (fun y hy hg => ⟨0, by rw [h y hy hg]; norm_num⟩)
  exact ⟨z, hz, by norm_num at hd; exact hd⟩

end SmoothSim

theorem OMA.solution : type_of% @OMA.S_mo_468790.main := by
  exact OMA.R_mo_468790_R3.main SmoothSim.arithmetic SmoothSim.geometry
