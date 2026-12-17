import Transfer
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic

/-!
# The density of the exceptional 5-smooth intervals

Source: Jakub Konieczny, https://mathoverflow.net/questions/468790.
Statement: @MMexicann. Covering and counting argument: @TheUnicat (LTS R2).
The lower bound uses OpenAI's PeriodLists.assembled in openai/math.
-/

open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.CurvePeriods

namespace SmoothGap

lemma log_period (p : ℕ) (hp : 0 < p) : Real.log p ∈ PeriodReal := by
  apply mem_periodReal.mpr
  apply Curves.log_mem_periodField
  rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hp), Complex.ofReal_natCast]
  exact natCast_mem qbar p

lemma members (i : Fin 3) : ![Real.log 2, Real.log 3, Real.log 5] i ∈ PeriodReal := by
  fin_cases i
  · simpa using log_period 2 (by decide)
  · simpa using log_period 3 (by decide)
  · simpa using log_period 5 (by decide)

/-- Specialize the minimum estimate for three independent periods. -/
theorem log_box (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, ∀ x : Fin 3 → ℤ,
      (∑ i, (x i : ℝ) * ![Real.log 2, Real.log 3, Real.log 5] i) ≠ 0 →
      ‖x‖ ≤ H → H ^ (-2 - δ) ≤
        |∑ i, (x i : ℝ) * ![Real.log 2, Real.log 3, Real.log 5] i| := by
  have lists : Approx.ListLaw PeriodReal := Approx.PeriodLists.assembled
  have law := lists.independent _ independent members
  change Approx.ListResult (![Real.log 2, Real.log 3, Real.log 5] : Fin 3 → ℝ)
    ((Fintype.card (Fin 3) : ℝ) - 1) at law
  rw [show (Fintype.card (Fin 3) : ℝ) - 1 = 2 by norm_num] at law
  have h := Approx.MinResult.asymptotic law δ hδ
  filter_upwards [h] with H hH
  exact hH.1

theorem global_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      C ≤ |a * Real.log 2 + b * Real.log 3 + c * Real.log 5| *
        ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10) := by
  apply uniform_bound
  simpa only [show (-2 : ℝ) - 1/10 = -(21/10) by norm_num] using
    log_box (1/10) (by norm_num)

theorem three_nonzero : OMA.R_mo_468790_R2.H1 := by
  obtain ⟨C,hC,h⟩ := global_bound
  exact ⟨C,hC,fun a b c ha _ _ => h a b c (.inl ha)⟩

theorem coordinate_zero : OMA.R_mo_468790_R2.H2 := by
  obtain ⟨C,hC,h⟩ := global_bound
  exact ⟨C,hC,fun a b c hn _ => h a b c hn⟩

end SmoothGap

theorem OMA.solution : type_of% @OMA.S_mo_468790.main := by
  exact OMA.R_mo_468790_R2.main SmoothGap.three_nonzero SmoothGap.coordinate_zero
