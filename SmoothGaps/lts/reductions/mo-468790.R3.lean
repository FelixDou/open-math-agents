import OMAStatements.S_mo_468790
import Mathlib

-- Reduction of mo-468790 via simultaneous approximation and lattice transference.
-- H1 concerns rational approximations with a common denominator only.
-- H2 is independent of the logarithms, in dimension three.
-- The scale C/Q in H1 is precisely the dual condition needed for a covering
-- with error o(1/X) and two coefficients of size at most X.
-- Elementary logarithm and counting lemmas adapted from @TheUnicat (R2).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/reductions/mo-468790.R2.lean

namespace OMA.R_mo_468790_R3

open Finset OMA.S_mo_468790

/-- No simultaneous approximation to the two base-two logarithms at scale C/Q. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ Q : ℝ in Filter.atTop, ∀ q p r : ℤ,
    q ≠ 0 → |(q : ℝ)| ≤ Q →
    C / Q ≤ max |q * Real.logb 2 3 - p| |q * Real.logb 2 5 - r|

/-- The dimension-three inhomogeneous transference principle, with sup norm. -/
def H2 : Prop :=
  ∀ (Γ : Submodule ℤ (Fin 3 → ℝ)) (x : Fin 3 → ℝ),
    (∀ y : Fin 3 → ℝ, (∀ i, |y i| ≤ 9) →
      (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → y ⬝ᵥ x = 0) →
    ∃ z ∈ Γ, ‖z - x‖ ≤ 1

lemma al_pos : 0 < (Real.logb 2 3) := Real.logb_pos (by norm_num) (by norm_num)
lemma be_pos : 0 < (Real.logb 2 5) := Real.logb_pos (by norm_num) (by norm_num)
lemma al_lt : (Real.logb 2 3) < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
lemma be_lt : (Real.logb 2 5) < 3 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

lemma logb_smooth (a b c : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c) = (a : ℝ) + b * (Real.logb 2 3) + c * (Real.logb 2 5) := by
  have h2 : (2 : ℝ) ^ a ≠ 0 := by positivity
  have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
  have h5 : (5 : ℝ) ^ c ≠ 0 := by positivity
  rw [Real.logb_mul (mul_ne_zero h2 h3) h5, Real.logb_mul h2 h3, Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

/-- The dual lattice of the scaled approximation problem.
Testing the three generators produces the common denominator q. -/
lemma lattice_cover (h2 : H2) {X e : ℝ} (hx : 0 < X) (he : 0 < e)
    (hsep : ∀ q p r : ℤ, q ≠ 0 → |(q : ℝ)| ≤ 9 / e →
       9 / X < max |q * (Real.logb 2 3) - p| |q * (Real.logb 2 5) - r|) (t : ℝ) :
    ∃ a b c : ℤ, |(b : ℝ)| ≤ X ∧ |(c : ℝ)| ≤ X ∧
      |t - (a + b * (Real.logb 2 3) + c * (Real.logb 2 5))| ≤ e := by
  let v (a b c : ℤ) : Fin 3 → ℝ := ![(a + b * (Real.logb 2 3) + c * (Real.logb 2 5)) / e, b / X, c / X]
  let Γ : Submodule ℤ (Fin 3 → ℝ) :=
    { carrier := {z | ∃ a b c : ℤ, z = v a b c}
      add_mem' := by
        rintro _ _ ⟨a,b,c,rfl⟩ ⟨a',b',c',rfl⟩
        refine ⟨a+a',b+b',c+c',?_⟩
        ext i
        fin_cases i <;> simp [v] <;> ring
      zero_mem' := by
        refine ⟨0,0,0,?_⟩
        ext i
        fin_cases i <;> simp [v]
      smul_mem' := by
        rintro k _ ⟨a,b,c,rfl⟩
        refine ⟨k*a,k*b,k*c,?_⟩
        ext i
        fin_cases i <;> simp [v, zsmul_eq_mul] <;> ring }
  have hv (a b c : ℤ) : v a b c ∈ Γ := ⟨a,b,c,rfl⟩
  let x : Fin 3 → ℝ := ![t / e, 0, 0]
  have test : ∀ y : Fin 3 → ℝ, (∀ i, |y i| ≤ 9) →
      (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → y ⬝ᵥ x = 0 := by
    intro y hy hyint
    obtain ⟨q,hq⟩ := hyint _ (hv 1 0 0)
    obtain ⟨p,hp⟩ := hyint _ (hv 0 1 0)
    obtain ⟨r,hr⟩ := hyint _ (hv 0 0 1)
    have hy0 : y 0 / e = (q:ℝ) := by
      simpa [dotProduct, Fin.sum_univ_three, v, div_eq_mul_inv] using hq
    have hp' : y 0 * ((Real.logb 2 3) / e) + y 1 * (1 / X) = (p:ℝ) := by
      simpa [dotProduct, Fin.sum_univ_three, v] using hp
    have hr' : y 0 * ((Real.logb 2 5) / e) + y 2 * (1 / X) = (r:ℝ) := by
      simpa [dotProduct, Fin.sum_univ_three, v] using hr
    have hzero : q = 0 := by
      by_contra hq'
      have hsize : |(q:ℝ)| ≤ 9 / e := by
        rw [← hy0, abs_div, abs_of_pos he]
        exact div_le_div_of_nonneg_right (hy 0) he.le
      apply (not_le_of_gt (hsep q p r hq' hsize))
      have aux (i : Fin 3) : |-(y i / X)| ≤ 9 / X := by
        rw [abs_neg, abs_div, abs_of_pos hx]
        exact div_le_div_of_nonneg_right (hy i) hx.le
      rw [← hy0, ← hp', ← hr']
      refine max_le ?_ ?_
      · rw [show y 0 / e * (Real.logb 2 3) - (y 0 * ((Real.logb 2 3) / e) + y 1 * (1 / X)) = -(y 1 / X) by ring]
        exact aux 1
      · rw [show y 0 / e * (Real.logb 2 5) - (y 0 * ((Real.logb 2 5) / e) + y 2 * (1 / X)) = -(y 2 / X) by ring]
        exact aux 2
    have h0 : y 0 = 0 := by
      rw [hzero, Int.cast_zero, div_eq_zero_iff] at hy0
      exact hy0.resolve_right he.ne'
    simp [dotProduct, Fin.sum_univ_three, x, h0]
  obtain ⟨z,hz,hd⟩ := h2 Γ x test
  obtain ⟨a,b,c,rfl⟩ := (show ∃ a b c : ℤ, z = v a b c from hz)
  have hh := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mp hd
  refine ⟨a,b,c,?_,?_,?_⟩
  · have hb : |(b:ℝ) / X| ≤ 1 := by simpa [v,x,abs_div] using hh 1
    rwa [abs_div, abs_of_pos hx, div_le_iff₀ hx, one_mul] at hb
  · have hc : |(c:ℝ) / X| ≤ 1 := by simpa [v,x,abs_div] using hh 2
    rwa [abs_div, abs_of_pos hx, div_le_iff₀ hx, one_mul] at hc
  · have ha : |(a + b * (Real.logb 2 3) + c * (Real.logb 2 5)) / e - t / e| ≤ 1 := by simpa [v,x] using hh 0
    rwa [← sub_div, abs_div, abs_of_pos he, div_le_iff₀ he, one_mul, abs_sub_comm] at ha

lemma cover (h1 : H1) (h2 : H2) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ t : ℝ, ∃ a b c : ℤ, |(b:ℝ)| ≤ X ∧ |(c:ℝ)| ≤ X ∧
      |t - (a + b * (Real.logb 2 3) + c * (Real.logb 2 5))| ≤ η / X := by
  have ht : Filter.Tendsto (fun X : ℝ => 9 * X / η) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 9)).atTop_div_const hη
  filter_upwards [ht.eventually (h1 (90/η) (by positivity)), Filter.eventually_gt_atTop 0]
    with X hs hx
  apply lattice_cover h2 hx (by positivity)
  intro q p r hq hsize
  rw [div_div_eq_mul_div] at hsize
  refine lt_of_lt_of_le ?_ (hs q p r hq hsize)
  field_simp
  norm_num

lemma positive_shift {X e y : ℝ} (hx : 1 ≤ X) (hy : 16 * X ≤ y) (he : 0 < e)
    (cov : ∀ t : ℝ, ∃ a b c : ℤ, |(b : ℝ)| ≤ X ∧ |(c : ℝ)| ≤ X ∧
      |t - (a + b * (Real.logb 2 3) + c * (Real.logb 2 5))| ≤ e) :
    ∃ a b c : ℕ, y < a + b * (Real.logb 2 3) + c * (Real.logb 2 5) ∧ a + b * (Real.logb 2 3) + c * (Real.logb 2 5) ≤ y + 3 * e := by
  let M := ⌈X⌉
  have hm : X ≤ (M : ℝ) := Int.le_ceil X
  have hm' : (M : ℝ) < X + 1 := Int.ceil_lt_add_one X
  obtain ⟨a,b,c,hb,hc,herr⟩ := cov (y + 2*e - M * (Real.logb 2 3) - M * (Real.logb 2 5))
  rw [abs_le] at hb hc herr
  have hbl : 0 ≤ b + M := by exact_mod_cast (show 0 ≤ (b:ℝ) + M by linarith)
  have hcl : 0 ≤ c + M := by exact_mod_cast (show 0 ≤ (c:ℝ) + M by linarith)
  have ub : ((b : ℝ) + M) * (Real.logb 2 3) ≤ 3 * X * 2 :=
    mul_le_mul (by linarith) al_lt.le al_pos.le (by linarith)
  have uc : ((c : ℝ) + M) * (Real.logb 2 5) ≤ 3 * X * 3 :=
    mul_le_mul (by linarith) be_lt.le be_pos.le (by linarith)
  have ha : 0 ≤ a := by exact_mod_cast (show 0 ≤ (a : ℝ) by linarith)
  refine ⟨a.toNat,(b + M).toNat,(c + M).toNat,?_⟩
  have cast (x : ℤ) (h : 0 ≤ x) : (x.toNat : ℝ) = (x : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h
  rw [cast a ha, cast _ hbl, cast _ hcl, Int.cast_add, Int.cast_add]
  constructor <;> linarith

lemma exp_gap {Y S e : ℝ} (hY : 0 < Y) (hS : 0 < S)
    (he : 3 * e ≤ 1) (hl : Real.logb 2 Y < Real.logb 2 S)
    (hu : Real.logb 2 S ≤ Real.logb 2 Y + 3 * e) :
    Y < S ∧ S ≤ Y + 6 * e * Y := by
  refine ⟨(Real.logb_lt_logb_iff (by norm_num) hY hS).mp hl, ?_⟩
  have ht := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hS).mp hu
  rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hY] at ht
  have hsmall : (2:ℝ) ^ (3 * e) ≤ 1 + 6 * e := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hp : 0 < 3 * e := by linarith
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha : |Real.log 2 * (3 * e)| ≤ 3 * e := by
      rw [abs_of_pos (mul_pos hlog hp)]
      exact mul_le_of_le_one_left hp.le (by linarith [Real.log_two_lt_d9])
    linarith [(abs_le.mp (Real.abs_exp_sub_one_le (ha.trans he))).2]
  linarith [mul_le_mul_of_nonneg_left hsmall hY.le]

lemma smooth_mem (a b c : ℕ) : 2 ^ a * 3 ^ b * 5 ^ c ∈ Nat.smoothNumbers 6 := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega

lemma odd_smooth : ∀ m : ℕ, m ∈ Nat.smoothNumbers 6 → Odd m → ∃ b c : ℕ, m = 3 ^ b * 5 ^ c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm ho
    by_cases h1 : m = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, q = m.minFac := ⟨_, rfl⟩
      have hp : q.Prime := hq ▸ Nat.minFac_prime h1
      have hd : q ∣ m := hq ▸ Nat.minFac_dvd m
      have hlt : q < 6 := (Nat.mem_smoothNumbers'.1 hm) _ hp hd
      have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hm
      have hq2 : q ≠ 2 := by
        intro h
        rw [h] at hd
        exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hd)
      obtain ⟨m', hm'⟩ := hd
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h] at hm'; simp at hm'; exact absurd hm' hm0
        · exact h
      have hm'lt : m' < m := by
        have := hp.two_le
        nlinarith
      have hsm' : m' ∈ Nat.smoothNumbers 6 := Nat.mem_smoothNumbers_of_dvd hm ⟨q, by rw [hm']; ring⟩
      have hodd' : Odd m' := Odd.of_dvd_nat ho ⟨q, by rw [hm']; ring⟩
      obtain ⟨b, c, hbc⟩ := ih m' hm'lt hsm' hodd'
      have h35 : q = 3 ∨ q = 5 := by
        have := hp.two_le
        interval_cases q <;> first | omega | exact absurd hp (by decide)
      rcases h35 with h | h
      · exact ⟨b + 1, c, by rw [hm', hbc, h]; ring⟩
      · exact ⟨b, c + 1, by rw [hm', hbc, h]; ring⟩

lemma J_card_le (lo : ℕ) : (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card ≤ lo := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Ico]; omega

lemma J_card_le_of_smooth (lo s : ℕ) (hs : s ∈ Nat.smoothNumbers 6) (h : lo < s) :
    (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card ≤ s - lo := by
  classical
  have : (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))) ⊆ Finset.Ico lo s := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rw [Finset.mem_Ico]
    exact ⟨hn.1.1, hn.2 s hs h⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Nat.card_Ico]

lemma exceptional_mem_J {n : ℕ} (hn : n ∈ exceptional) :
    ∃ b c : ℕ, 3 ^ b * 5 ^ c ≤ n ∧ n ∈ (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ b * 5 ^ c < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ b * 5 ^ c) (2 * (3 ^ b * 5 ^ c)))) := by
  classical
  obtain ⟨lo, hi, hlo, hhi, hodd, hmem, hno⟩ := hn
  obtain ⟨b, c, hbc⟩ := odd_smooth lo hlo hodd
  rw [Set.mem_Ico] at hmem
  have hlo0 : 0 < lo := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hlo)
  have key : ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m := by
    intro m hm hlm
    have := hno m hm
    rw [Set.mem_Ioo] at this
    have : hi ≤ m := by
      by_contra hcon
      exact this ⟨hlm, not_le.mp hcon⟩
    omega
  have h2 : 2 * lo ∈ Nat.smoothNumbers 6 :=
    Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt (by norm_num) (by norm_num)) hlo
  refine ⟨b, c, hbc ▸ hmem.1, ?_⟩
  rw [← hbc]
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨hmem.1, key _ h2 (by omega)⟩, key⟩

/-- Geometric sum of the terms `u 5^c` below `N`. -/
lemma geo (u N : ℝ) (hu : 0 < u) (hN : 0 ≤ N) (B : ℕ) :
    ∑ c ∈ Finset.range B, (if u * 5 ^ c < N then u * 5 ^ c else 0) ≤ 5 / 4 * N := by
  have hfull : ∀ B : ℕ, ∑ c ∈ Finset.range B, u * (5 : ℝ) ^ c ≤ u * 5 ^ B / 4 := by
    intro B
    induction B with
    | zero => simp; positivity
    | succ B ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  induction B with
  | zero => simp; positivity
  | succ B ih =>
    rw [Finset.sum_range_succ]
    by_cases h : u * 5 ^ B < N
    · rw [if_pos h]
      have h1 : ∑ c ∈ Finset.range B, (if u * (5 : ℝ) ^ c < N then u * 5 ^ c else 0)
          ≤ ∑ c ∈ Finset.range B, u * (5 : ℝ) ^ c := by
        apply Finset.sum_le_sum
        intro c _
        split_ifs
        · exact le_rfl
        · positivity
      have h2 := hfull B
      linarith
    · rw [if_neg h]; linarith


lemma card_le_sum (N : ℕ) [DecidablePred (· ∈ exceptional)] :
    ((range N).filter (· ∈ exceptional)).card ≤ ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ p.1 * 5 ^ p.2 < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ p.1 * 5 ^ p.2) (2 * (3 ^ p.1 * 5 ^ p.2)))).card := by
  classical
  have hsub : (range N).filter (· ∈ exceptional) ⊆ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).biUnion (fun p => (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ p.1 * 5 ^ p.2 < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ p.1 * 5 ^ p.2) (2 * (3 ^ p.1 * 5 ^ p.2))))) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    obtain ⟨b, c, hle, hJ⟩ := exceptional_mem_J hn.2
    rw [mem_biUnion]
    refine ⟨(b, c), ?_, hJ⟩
    have hlt : 3 ^ b * 5 ^ c < N := lt_of_le_of_lt hle hn.1
    have hB : ∀ e : ℕ, 2 ^ e < N → e < Nat.log 2 N + 1 := by
      intro e he
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_trans he this)
    have h5 : 0 < 5 ^ c := by positivity
    have h3 : 0 < 3 ^ b := by positivity
    have hb : 2 ^ b < N := by
      calc 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
        _ ≤ 3 ^ b * 5 ^ c := Nat.le_mul_of_pos_right _ h5
        _ < N := hlt
    have hc : 2 ^ c < N := by
      calc 2 ^ c ≤ 5 ^ c := Nat.pow_le_pow_left (by norm_num) c
        _ ≤ 3 ^ b * 5 ^ c := Nat.le_mul_of_pos_left _ h3
        _ < N := hlt
    rw [mem_filter, mem_product, mem_range, mem_range]
    exact ⟨⟨hB b hb, hB c hc⟩, hlt⟩
  exact (card_le_card hsub).trans card_biUnion_le

lemma J_card_gap (ε : ℝ) (Y0 : ℕ)
    (hY0 : ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ, (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
      (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y)
    (lo : ℕ) (hlo : Y0 ≤ lo) : ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card : ℝ) ≤ ε * lo / Real.logb 2 lo := by
  obtain ⟨a, b, c, h1, h2⟩ := hY0 lo hlo
  have hS : lo < 2 ^ a * 3 ^ b * 5 ^ c := by exact_mod_cast h1
  have h3 := J_card_le_of_smooth lo _ (smooth_mem a b c) hS
  have h4 : ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card : ℝ) ≤ ((2 ^ a * 3 ^ b * 5 ^ c - lo : ℕ) : ℝ) := by exact_mod_cast h3
  rw [Nat.cast_sub hS.le] at h4
  push_cast at h4
  linarith

/-- Bound for one term: `w^4` plays the role of `√N`, and `l = log₂ N`. -/
lemma term_bound (ε : ℝ) (hε : 0 < ε) (Y0 : ℕ)
    (hY0 : ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ, (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
      (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y)
    (N : ℕ) (hN4 : 4 ≤ N) (hNY : Y0 * Y0 ≤ N) (w : ℝ) (_hw : 0 ≤ w) (hw8 : w ^ 8 = N) (lo : ℕ) :
    ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card : ℝ) ≤ w ^ 4 + 2 * ε / Real.logb 2 N * lo := by
  have hNpos : (0 : ℝ) < N := by have : 0 < N := by omega
                                 exact_mod_cast this
  have hl : 1 ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hNpos]
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    simpa using (by linarith : (2 : ℝ) ≤ N)
  have hl0 : 0 < Real.logb 2 N := by linarith
  have hlo0 : (0 : ℝ) ≤ lo := Nat.cast_nonneg lo
  by_cases hcase : lo * lo < N
  · have h1 : ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card : ℝ) ≤ lo := by exact_mod_cast J_card_le lo
    have h2 : (lo : ℝ) ≤ w ^ 4 := by
      by_contra hcon
      push Not at hcon
      have : (w ^ 4) ^ 2 < (lo : ℝ) ^ 2 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
      have e : (w ^ 4) ^ 2 = N := by rw [← hw8]; ring
      have : (N : ℝ) < (lo : ℝ) * lo := by rw [e] at this; nlinarith
      have : N < lo * lo := by exact_mod_cast this
      omega
    have h3 : 0 ≤ 2 * ε / Real.logb 2 N * lo := by positivity
    linarith
  · push Not at hcase
    have hloY : Y0 ≤ lo := by
      by_contra hcon
      push Not at hcon
      have : lo * lo < Y0 * Y0 := Nat.mul_self_lt_mul_self hcon
      omega
    have hlo2 : 2 ≤ lo := by
      by_contra hcon
      push Not at hcon
      have : lo * lo ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hlopos : (0 : ℝ) < lo := by have : 0 < lo := by omega
                                     exact_mod_cast this
    have h1 := J_card_gap ε Y0 hY0 lo hloY
    have hlog : Real.logb 2 N ≤ 2 * Real.logb 2 lo := by
      have : (N : ℝ) ≤ (lo : ℝ) ^ 2 := by
        have : (N : ℝ) ≤ ((lo * lo : ℕ) : ℝ) := by exact_mod_cast hcase
        push_cast at this; nlinarith
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hNpos this
      rwa [Real.logb_pow] at h
    have hlolog : 0 < Real.logb 2 lo := by linarith
    have h2 : ε * lo / Real.logb 2 lo ≤ 2 * ε / Real.logb 2 N * lo := by
      rw [div_le_iff₀ hlolog]
      have e : 2 * ε / Real.logb 2 N * lo * Real.logb 2 lo
          = ε * lo * (2 * Real.logb 2 lo / Real.logb 2 N) := by field_simp
      rw [e]
      have : 1 ≤ 2 * Real.logb 2 lo / Real.logb 2 N := by rw [le_div_iff₀ hl0]; linarith
      have hε' : 0 ≤ ε * lo := by positivity
      nlinarith
    have h3 : 0 ≤ w ^ 4 := by positivity
    linarith


lemma sum_lo_le (N : ℕ) :
    ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * (5 / 4 * N) := by
  rw [sum_filter, sum_product]
  have hinner : ∀ b ∈ range (Nat.log 2 N + 1),
      ∑ c ∈ range (Nat.log 2 N + 1),
        (if 3 ^ (b, c).1 * 5 ^ (b, c).2 < N then ((3 ^ (b, c).1 * 5 ^ (b, c).2 : ℕ) : ℝ) else 0)
        ≤ 5 / 4 * N := by
    intro b _
    have hgeo := geo ((3 : ℝ) ^ b) N (by positivity) (Nat.cast_nonneg N) (Nat.log 2 N + 1)
    refine le_trans (le_of_eq ?_) hgeo
    apply sum_congr rfl
    intro c _
    have hiff : (3 ^ b * 5 ^ c < N) ↔ ((3 : ℝ) ^ b * 5 ^ c < (N : ℝ)) := by
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    by_cases h : 3 ^ b * 5 ^ c < N
    · rw [if_pos h, if_pos (hiff.1 h)]; push_cast; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  calc _ ≤ ∑ _b ∈ range (Nat.log 2 N + 1), (5 / 4 * (N : ℝ)) := sum_le_sum hinner
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma card_P_le (N : ℕ) : ((((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  have : (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card ≤ (Nat.log 2 N + 1) * (Nat.log 2 N + 1) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_range]
  exact_mod_cast this

lemma count_bound (hg : (∀ ε : ℝ, 0 < ε → ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ,
    (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
    (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y)) (ε : ℝ) (hε : 0 < ε) [DecidablePred (· ∈ exceptional)] :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (((range N).filter (· ∈ exceptional)).card : ℝ) ≤ 6 * ε * N := by
  obtain ⟨Y0, hY0⟩ := hg ε hε
  refine ⟨max (max 4 (Y0 * Y0)) ⌈(1024 / ε) ^ 8⌉₊, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNY : Y0 * Y0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : (1024 / ε) ^ 8 ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil ((1024 / ε) ^ 8)
    have h2 : ((⌈(1024 / ε) ^ 8⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  have hNR4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = (N : ℝ) ^ ((1 : ℝ) / 8) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; positivity
  have hw8 : w ^ 8 = N := by
    rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hwbig : 1024 / ε ≤ w := by
    by_contra hcon
    push Not at hcon
    have : w ^ 8 < (1024 / ε) ^ 8 := pow_lt_pow_left₀ hcon hw0.le (by norm_num)
    linarith
  have hw1 : 1 ≤ w := by
    by_contra hcon
    push Not at hcon
    have : w ^ 8 < 1 ^ 8 := pow_lt_pow_left₀ hcon hw0.le (by norm_num)
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.logb 2 N := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_logb_iff_rpow_le (by norm_num) hNpos]
    simpa using (by linarith : (2 : ℝ) ≤ N)
  have hl16 : l ≤ 16 * w := by
    have hlogw : Real.log N = 8 * Real.log w := by
      rw [hwdef, Real.log_rpow hNpos]; ring
    have h1 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw0
    have h2 : (0.5 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    rw [hl, Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((Nat.log 2 N + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hB2 : B ≤ 2 * l := by
    have := Real.natLog_le_logb N 2
    rw [hB, hl]; push_cast at this ⊢; linarith
  have h1 : (((range N).filter (· ∈ exceptional)).card : ℝ)
      ≤ ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ p.1 * 5 ^ p.2 < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ p.1 * 5 ^ p.2) (2 * (3 ^ p.1 * 5 ^ p.2)))).card : ℝ) := by
    exact_mod_cast card_le_sum N
  have h2 : ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ p.1 * 5 ^ p.2 < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ p.1 * 5 ^ p.2) (2 * (3 ^ p.1 * 5 ^ p.2)))).card : ℝ)
      ≤ ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), (w ^ 4 + 2 * ε / l * ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ)) := by
    apply sum_le_sum
    intro p _
    rw [hl]
    exact term_bound ε hε Y0 hY0 N hN4 hNY w hw0.le hw8 _
  have h3 : ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), (w ^ 4 + 2 * ε / l * ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ))
      = (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card * w ^ 4 + 2 * ε / l * ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
  have h4 := card_P_le N
  have h5 := sum_lo_le N
  rw [← hB] at h4 h5
  have hl0 : 0 < l := by linarith
  have hw4 : 0 ≤ w ^ 4 := by positivity
  have hc : 0 ≤ 2 * ε / l := by positivity
  have t1 : ((((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card : ℝ) * w ^ 4 ≤ ε * N := by
    calc ((((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card : ℝ) * w ^ 4 ≤ (B * B) * w ^ 4 := by gcongr
      _ ≤ ((2 * l) * (2 * l)) * w ^ 4 := by gcongr
      _ ≤ ((2 * (16 * w)) * (2 * (16 * w))) * w ^ 4 := by gcongr
      _ = 1024 * w ^ 6 := by ring
      _ ≤ (ε * w ^ 2) * w ^ 6 := by
          gcongr
          have : 1024 ≤ ε * w := by rw [div_le_iff₀ hε] at hwbig; linarith
          nlinarith
      _ = ε * w ^ 8 := by ring
      _ = ε * N := by rw [hw8]
  have t2 : 2 * ε / l * ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) ≤ 5 * ε * N := by
    calc 2 * ε / l * ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ)
        ≤ 2 * ε / l * (B * (5 / 4 * N)) := by gcongr
      _ ≤ 2 * ε / l * ((2 * l) * (5 / 4 * N)) := by gcongr
      _ = 5 * ε * N := by field_simp; ring
  linarith

theorem main_of_gap (hg : (∀ ε : ℝ, 0 < ε → ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ,
    (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
    (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y)) : Filter.Tendsto exceptionalProportion Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨N0, hN0⟩ := count_bound hg (e / 12) (by positivity)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have h := hN0 N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  rw [Real.dist_eq, sub_zero]
  unfold exceptionalProportion
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  calc (((range N).filter (· ∈ exceptional)).card : ℝ) ≤ 6 * (e / 12) * N := by convert h
    _ < e * N := by nlinarith

/-- Scale the signed approximation so that shifting the exponents stays
within the available logarithmic height. -/
lemma gap (h1 : H1) (h2 : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ,
      (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
      (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y := by
  let η := ε / 96
  have hη : 0 < η := by unfold η; positivity
  have hl : Filter.Tendsto (fun Y : ℕ => Real.logb 2 Y / 16) Filter.atTop Filter.atTop :=
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  apply Filter.eventually_atTop.mp
  filter_upwards [hl.eventually (cover h1 h2 η hη), hl.eventually (Filter.eventually_ge_atTop 1),
    hl.eventually (Filter.eventually_ge_atTop (3 * η)), Filter.eventually_gt_atTop (0:ℕ)]
    with Y cov hx hlarge hy
  let X := Real.logb 2 Y / 16
  have hx0 : 0 < X := lt_of_lt_of_le zero_lt_one hx
  have hsmall : 3 * (η / X) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hx0, one_mul]
    exact hlarge
  obtain ⟨a,b,c,h₁,h₂⟩ := positive_shift (X := X) (y := Real.logb 2 Y)
    hx (by dsimp [X]; linarith) (div_pos hη hx0) cov
  rw [← logb_smooth] at h₁ h₂
  obtain ⟨ha,hb⟩ := exp_gap (by positivity) (by positivity) hsmall h₁ h₂
  refine ⟨a,b,c,ha,?_⟩
  convert hb using 1
  dsimp [X,η]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_468790.main := by
  intro h1 h2
  exact main_of_gap (gap h1 h2)

end OMA.R_mo_468790_R3
