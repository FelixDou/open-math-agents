module

public import Mathlib
public import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
public import OAI.NumberTheory.Transcendence.Curves.PeriodBasic

@[expose] public section

/-!
# How often does the preceding 5-smooth number have odd parity?

Jakub Konieczny, MathOverflow 468790, 10 April 2024.
https://mathoverflow.net/questions/468790

The results at the end are `OMA.S_mo_468790.main` (density zero),
`SmoothGap.rate` (matching logarithmic exponents) and
`SmoothGap.log_ratio_natural` (the limiting logarithmic exponent).

The two definitions and the final theorem statement are those of @MMexicann
in the Left to Solve repository. The proof replaces the original placeholder.
Selected lemmas below are adapted from @TheUnicat's R2 for the same problem.
The period estimate is proved in OpenAI's math repository. See NOTICE and
the accompanying proof note for the exact versions and provenance.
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

/-!
## Counting and rounding lemmas used from the existing reduction

Credit: @TheUnicat
Source: https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/reductions/mo-468790.R2.lean
Only the elementary lemmas are retained. Conditional results and hypotheses
are omitted. The namespace and conditional rewrites have been updated.
-/

namespace SmoothGap.Basic
open Finset OMA.S_mo_468790

lemma al_pos : 0 < (Real.logb 2 3) := Real.logb_pos (by norm_num) (by norm_num)
lemma be_pos : 0 < (Real.logb 2 5) := Real.logb_pos (by norm_num) (by norm_num)
lemma al_lt : (Real.logb 2 3) < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
lemma be_lt : (Real.logb 2 5) < 3 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

lemma form_eq (a b c : ℤ) :
    a * Real.log 2 + b * Real.log 3 + c * Real.log 5 = Real.log 2 * (a + b * (Real.logb 2 3) + c * (Real.logb 2 5)) := by
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.logb]; field_simp

/-- Dirichlet's pigeonhole in two variables. -/
lemma pigeon (x y : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ a b c : ℤ, (b ≠ 0 ∨ c ≠ 0) ∧ |b| ≤ Q ∧ |c| ≤ Q ∧ |a + b * x + c * y| ≤ 1 / (Q : ℝ) ^ 2 := by
  classical
  have hQ0 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  let f : ℕ × ℕ → ℕ := fun p => ⌊Int.fract (p.1 * x + p.2 * y) * (Q : ℝ) ^ 2⌋₊
  let S : Finset (ℕ × ℕ) := Finset.range (Q + 1) ×ˢ Finset.range (Q + 1)
  have hmap : ∀ p ∈ S, f p ∈ Finset.range (Q ^ 2) := by
    intro p _
    simp only [f, Finset.mem_range]
    rw [Nat.floor_lt (by positivity)]
    have := Int.fract_lt_one (p.1 * x + p.2 * y)
    push_cast
    nlinarith
  have hcard : (Finset.range (Q ^ 2)).card < S.card := by
    simp only [S, Finset.card_product, Finset.card_range]; nlinarith
  obtain ⟨p, hp, q, hq, hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  simp only [S, Finset.mem_product, Finset.mem_range] at hp hq
  set u := p.1 * x + p.2 * y with hu
  set v := q.1 * x + q.2 * y with hv
  have hclose : |Int.fract u - Int.fract v| < 1 / (Q : ℝ) ^ 2 := by
    have h1 := Nat.floor_le (a := Int.fract u * (Q : ℝ) ^ 2) (by have := Int.fract_nonneg u; positivity)
    have h2 := Nat.lt_floor_add_one (Int.fract u * (Q : ℝ) ^ 2)
    have h3 := Nat.floor_le (a := Int.fract v * (Q : ℝ) ^ 2) (by have := Int.fract_nonneg v; positivity)
    have h4 := Nat.lt_floor_add_one (Int.fract v * (Q : ℝ) ^ 2)
    have he : (⌊Int.fract u * (Q : ℝ) ^ 2⌋₊ : ℝ) = ⌊Int.fract v * (Q : ℝ) ^ 2⌋₊ := by
      have := congrArg (Nat.cast (R := ℝ)) hfe
      simpa [f] using this
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hQ0]; nlinarith
    · rw [lt_div_iff₀ hQ0]; nlinarith
  refine ⟨⌊v⌋ - ⌊u⌋, (p.1 : ℤ) - q.1, (p.2 : ℤ) - q.2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hne
    ext <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · have : ((⌊v⌋ - ⌊u⌋ : ℤ) : ℝ) + ((p.1 : ℤ) - (q.1 : ℤ) : ℤ) * x + ((p.2 : ℤ) - (q.2 : ℤ) : ℤ) * y
        = Int.fract u - Int.fract v := by
      simp only [Int.fract, hu, hv]; push_cast; ring
    rw [this]; exact hclose.le

lemma round_step (δ t : ℝ) (hδ : δ ≠ 0) :
    ∃ k : ℤ, |t - k * δ| ≤ |δ| / 2 ∧ |(k : ℝ)| ≤ |t| / |δ| + 1 := by
  refine ⟨round (t / δ), ?_, ?_⟩
  · have h := abs_sub_round (t / δ)
    have : t - round (t / δ) * δ = (t / δ - round (t / δ)) * δ := by field_simp
    rw [this, abs_mul]
    have := abs_nonneg δ
    nlinarith
  · have h := abs_sub_round (t / δ)
    have h2 : |(round (t / δ) : ℝ)| ≤ |t / δ| + |t / δ - round (t / δ)| := by
      have := abs_sub_abs_le_abs_sub ((round (t / δ) : ℝ)) (t / δ)
      rw [abs_sub_comm] at this; linarith
    rw [abs_div] at h2; linarith

lemma logb_smooth (a b c : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c) = (a : ℝ) + b * (Real.logb 2 3) + c * (Real.logb 2 5) := by
  have h2 : (2 : ℝ) ^ a ≠ 0 := by positivity
  have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
  have h5 : (5 : ℝ) ^ c ≠ 0 := by positivity
  rw [Real.logb_mul (mul_ne_zero h2 h3) h5, Real.logb_mul h2 h3, Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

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
    · rw [ite_eq_left h]
      have h1 : ∑ c ∈ Finset.range B, (if u * (5 : ℝ) ^ c < N then u * 5 ^ c else 0)
          ≤ ∑ c ∈ Finset.range B, u * (5 : ℝ) ^ c := by
        apply Finset.sum_le_sum
        intro c _
        split_ifs
        · exact le_rfl
        · positivity
      have h2 := hfull B
      linarith
    · rw [ite_eq_right h]; linarith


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
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]; push_cast; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]
  calc _ ≤ ∑ _b ∈ range (Nat.log 2 N + 1), (5 / 4 * (N : ℝ)) := sum_le_sum hinner
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma card_P_le (N : ℕ) : ((((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  have : (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card ≤ (Nat.log 2 N + 1) * (Nat.log 2 N + 1) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_range]
  exact_mod_cast this

end SmoothGap.Basic

/-!
## Rational independence by prime factorization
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

/-!
## The simultaneous lower bound for log 2, log 3 and log 5

The imported period theorem supplies the required minimum over boxes.
-/

section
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

end SmoothGap
end

/-!
## The lattice steps for a quantitative gap estimate

We use the two-variable pigeonhole lemma from R2. A bound on nonzero
linear forms also makes the step large enough for inexpensive rounding.
-/

namespace SmoothGap

open Filter SmoothGap.Basic

local notation "α" => Real.logb 2 3
local notation "β" => Real.logb 2 5

/-- An eventual estimate, with no exceptional directions. -/
def Separation : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℝ in atTop, ∀ a b c : ℤ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H → |(c : ℝ)| ≤ H →
    H ^ (-2 - δ) ≤ |a + b * α + c * β|

theorem separation_of_box
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℝ in atTop, ∀ x : Fin 3 → ℤ,
      (∑ i, (x i : ℝ) * ![Real.log 2, Real.log 3, Real.log 5] i) ≠ 0 →
      ‖x‖ ≤ H → H ^ (-2 - δ) ≤
        |∑ i, (x i : ℝ) * ![Real.log 2, Real.log 3, Real.log 5] i|) :
    Separation := by
  intro δ hδ
  filter_upwards [h δ hδ, eventually_ge_atTop 0] with H hH h0
  intro a b c hn ha hb hc
  have hv : ‖(![a,b,c] : Fin 3 → ℤ)‖ ≤ H := by
    rw [pi_norm_le_iff_of_nonneg h0]
    intro i
    rw [Int.norm_eq_abs]
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hsum : (∑ i, (![a,b,c] i : ℝ) * ![Real.log 2, Real.log 3, Real.log 5] i) =
      a * Real.log 2 + b * Real.log 3 + c * Real.log 5 := by
    simp [Fin.sum_univ_three]
  have hnz : a * Real.log 2 + b * Real.log 3 + c * Real.log 5 ≠ 0 := by
    intro he
    obtain ⟨rfl,rfl,rfl⟩ := log_zero a b c he
    simp at hn
  have he := hH ![a,b,c] (hsum ▸ hnz) hv
  rw [hsum, form_eq, abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))] at he
  exact he.trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith [Real.log_two_lt_d9]))

lemma absorb {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * X ^ a ≤ X ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0 : ℝ)] with X hX hx
  calc
    _ ≤ X ^ (b - a) * X ^ a := mul_le_mul_of_nonneg_right hX (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

lemma step (sep : Separation) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∃ u v w : ℤ,
      |(v : ℝ)| ≤ 2 * X ^ θ ∧ |(w : ℝ)| ≤ 2 * X ^ θ ∧
      (12 * X ^ θ) ^ (-2 - δ) ≤ |u + v * α + w * β| ∧
      |u + v * α + w * β| ≤ X ^ (-2 * θ) := by
  have ht : Tendsto (fun X : ℝ => 12 * X ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (sep δ hδ), eventually_ge_atTop 1] with X hsep hx
  have hx0 : 0 < X := by linarith
  have h1 := Real.one_le_rpow hx hθ.le
  let Q := ⌈X ^ θ⌉₊
  have hQ : X ^ θ ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ1 : 1 ≤ Q := by exact_mod_cast (h1.trans hQ)
  have hQ2 : (Q : ℝ) ≤ 2 * X ^ θ := by
    have : (Q : ℝ) < X ^ θ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  obtain ⟨u,v,w,hn,hv,hw,he⟩ := pigeon α β Q hQ1
  have hv' : |(v : ℝ)| ≤ 2 * X ^ θ := le_trans (by exact_mod_cast hv) hQ2
  have hw' : |(w : ℝ)| ≤ 2 * X ^ θ := le_trans (by exact_mod_cast hw) hQ2
  have hsmall : |u + v * α + w * β| ≤ X ^ (-2 * θ) := by
    apply he.trans
    rw [show (-2 : ℝ) * θ = -(θ * 2) by ring, Real.rpow_neg hx0.le,
        Real.rpow_mul hx0.le, Real.rpow_two, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  refine ⟨u,v,w,hv',hw',?_,hsmall⟩
  apply hsep u v w (.inr hn) _ (by linarith) (by linarith)
  have he1 := hsmall.trans (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
  have hv2 : |(v : ℝ) * α| ≤ (2 * X ^ θ) * 2 := by
    rw [abs_mul, abs_of_pos al_pos]
    exact mul_le_mul hv' al_lt.le al_pos.le (by positivity)
  have hw3 : |(w : ℝ) * β| ≤ (2 * X ^ θ) * 3 := by
    rw [abs_mul, abs_of_pos be_pos]
    exact mul_le_mul hw' be_lt.le be_pos.le (by positivity)
  rw [abs_le] at hv2 hw3 he1 ⊢
  constructor <;> linarith

end SmoothGap

namespace SmoothGap

open Filter

/-- Rounding at the next scale uses at most half the budget. -/
lemma rounding_budget {θ γ δ : ℝ} (hθ : θ < 1) (h :
    -2 * γ + θ * (2 + δ) + θ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ r z : ℝ, |r| ≤ (X / 2) ^ (-2 * γ) →
      (12 * X ^ θ) ^ (-2 - δ) ≤ |z| →
      (|r| / |z| + 1) * (2 * X ^ θ) ≤ X / 2 := by
  let A := (2⁻¹ : ℝ) ^ (-2 * γ) * 12 ^ (2 + δ)
  filter_upwards [absorb h (8 * A), absorb hθ 8, eventually_gt_atTop (0:ℝ)] with X h1 h2 hx
  rw [Real.rpow_one] at h1 h2
  intro r z hr hz
  have hmain : (X / 2) ^ (-2 * γ) / ((12 * X ^ θ) ^ (-2 - δ)) * (2 * X ^ θ) =
      (2 * A) * X ^ (-2 * γ + θ * (2 + δ) + θ) := by
    rw [div_eq_mul_inv X, Real.mul_rpow hx.le (by norm_num),
        show -2 - δ = -(2 + δ) by ring, Real.rpow_neg (by positivity), div_inv_eq_mul,
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx.le,
        Real.rpow_add hx, Real.rpow_add hx]
    unfold A
    ring
  rw [add_mul, one_mul]
  have hr' : |r| / |z| ≤ (X / 2) ^ (-2 * γ) / ((12 * X ^ θ) ^ (-2 - δ)) := by gcongr
  have he := mul_le_mul_of_nonneg_right hr' (show (0:ℝ) ≤ 2 * X ^ θ by positivity)
  rw [hmain] at he
  linarith

end SmoothGap

/-!
## Inhomogeneous approximation at every exponent below two

If the current exponent is 2γ, a step of size about X^(-2θ) costs at
most X^(3θ-2γ+o(1)) in either coordinate. Repeat with small increments.
-/

namespace SmoothGap

open Filter SmoothGap.Basic

local notation "α" => Real.logb 2 3
local notation "β" => Real.logb 2 5

def Cover (θ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, ∃ a b c : ℤ, |(b : ℝ)| ≤ X ∧ |(c : ℝ)| ≤ X ∧
    |t - (a + b * α + c * β)| ≤ X ^ (-2 * θ)

lemma cover_zero : Cover 0 := by
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
  intro t
  refine ⟨round t,0,0,by simpa,by simpa,?_⟩
  simpa using (abs_sub_round t).trans (by norm_num : (1:ℝ)/2 ≤ 1)

lemma cover_next (sep : Separation) {γ θ : ℝ} (prev : Cover γ)
    (ht : 0 < θ) (ht1 : θ < 1) (h : 3 * θ - 2 * γ < 1) : Cover θ := by
  let δ := (1 - (3 * θ - 2 * γ)) / 2
  have hd : 0 < δ := by unfold δ; linarith
  have hcost : -2 * γ + θ * (2 + δ) + θ < 1 := by
    have := mul_lt_of_lt_one_left hd ht1
    unfold δ at *
    linarith
  have tend : Tendsto (fun X : ℝ => X / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [tend.eventually prev, step sep ht hd, rounding_budget ht1 hcost,
    eventually_gt_atTop (0:ℝ)] with X hprev hs hbudget hx
  intro t
  obtain ⟨a,b,c,hb,hc,hr⟩ := hprev t
  obtain ⟨u,v,w,hv,hw,hl,hu⟩ := hs
  let r := t - (a + b * α + c * β)
  let z := u + v * α + w * β
  have hz : z ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hl)
  obtain ⟨k, hk, hk'⟩ := round_step z r hz
  have cost : |(k : ℝ)| * (2 * X ^ θ) ≤ X / 2 :=
    (mul_le_mul_of_nonneg_right hk' (by positivity)).trans (hbudget r z hr hl)
  have budget (p q : ℤ) (hp : |(p : ℝ)| ≤ X / 2) (hq : |(q : ℝ)| ≤ 2 * X ^ θ) :
      |((p + k*q : ℤ) : ℝ)| ≤ X := by
    push_cast
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg (k : ℝ))]
  refine ⟨a + k*u, b + k*v, c + k*w, budget b v hb hv, budget c w hc hw, ?_⟩
  push_cast
  rw [show t - ((a + k*u : ℝ) + (b + k*v) * α + (c + k*w) * β) =
    r - k * z by dsimp [r,z]; ring]
  exact hk.trans ((half_le_self (abs_nonneg z)).trans hu)

theorem cover_all (sep : Separation) {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) : Cover θ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * θ / (1 - θ))
  have hn0 : (0 : ℝ) < n := lt_trans (by exact div_pos (by positivity) (by linarith)) hn
  let d := θ / n
  have hd : 0 < d := by positivity
  have hd1 : θ + 2 * d < 1 := by
    rw [div_lt_iff₀ (by linarith)] at hn
    dsimp [d]
    field_simp
    linarith
  have loop (j : ℕ) (hj : (j : ℝ) * d ≤ θ) : Cover (j * d) := by
    induction j with
    | zero => simpa using cover_zero
    | succ j ih =>
      rw [Nat.cast_succ] at hj ⊢
      apply cover_next sep (ih (by linarith)) (by positivity) (by linarith)
      linarith
  have eq : (n : ℝ) * d = θ := mul_div_cancel₀ _ hn0.ne'
  exact eq ▸ loop n eq.le

end SmoothGap

/-!
## From a signed approximation to an actual smooth number

Translate the two free coefficients by an integer M ≥ X before rounding.
This leaves nonnegative exponents without disturbing the error in the target.
-/

namespace SmoothGap
open Filter SmoothGap.Basic
local notation "α" => Real.logb 2 3
local notation "β" => Real.logb 2 5

lemma positive_shift {X e y : ℝ} (hx : 1 ≤ X) (hy : 16 * X ≤ y) (he : 0 < e)
    (cov : ∀ t : ℝ, ∃ a b c : ℤ, |(b : ℝ)| ≤ X ∧ |(c : ℝ)| ≤ X ∧
      |t - (a + b * α + c * β)| ≤ e) :
    ∃ a b c : ℕ, y < a + b * α + c * β ∧ a + b * α + c * β ≤ y + 3 * e := by
  let M := ⌈X⌉
  have hm : X ≤ (M : ℝ) := Int.le_ceil X
  have hm' : (M : ℝ) < X + 1 := Int.ceil_lt_add_one X
  obtain ⟨a,b,c,hb,hc,herr⟩ := cov (y + 2*e - M * α - M * β)
  rw [abs_le] at hb hc herr
  have hbl : 0 ≤ b + M := by exact_mod_cast (show 0 ≤ (b:ℝ) + M by linarith)
  have hcl : 0 ≤ c + M := by exact_mod_cast (show 0 ≤ (c:ℝ) + M by linarith)
  have ub : ((b : ℝ) + M) * α ≤ 3 * X * 2 :=
    mul_le_mul (by linarith) al_lt.le al_pos.le (by linarith)
  have uc : ((c : ℝ) + M) * β ≤ 3 * X * 3 :=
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

/-- A uniform forward gap bound across the top half of the logarithmic range. -/
lemma short_gap (sep : Separation) {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℕ, 0 < Y → L ≤ 2 * Real.logb 2 Y →
      ∃ m ∈ Nat.smoothNumbers 6, Y < m ∧ (m : ℝ) ≤ Y + L ^ (-s) * Y := by
  let θ := (s + 2) / 4
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ < 1 := by unfold θ; linarith
  have hgap : -2 * θ < -s := by unfold θ; linarith
  have hlim : Tendsto (fun L : ℝ => L / 32) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hlim.eventually (cover_all sep ht ht'),
    absorb hgap (6 * (32⁻¹ : ℝ) ^ (-2 * θ)), eventually_ge_atTop 32] with L hcov hd hl
  intro Y hy hY
  have hl0 : 0 < L := by linarith
  let e := (L / 32) ^ (-2 * θ)
  have he : 0 < e := by unfold e; positivity
  have h6 : 6 * e ≤ L ^ (-s) := by
    dsimp [e]
    rw [div_eq_mul_inv, Real.mul_rpow hl0.le (by norm_num)]
    convert hd using 1
    ring
  have he1 : 3 * e ≤ 1 := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ L) (neg_nonpos.mpr hs.le)]
  obtain ⟨a,b,c,ha,hb⟩ := positive_shift (X := L / 32) (y := Real.logb 2 Y)
    (by linarith) (by linarith) he hcov
  rw [← logb_smooth] at ha hb
  obtain ⟨h₁,h₂⟩ := exp_gap (by positivity) (by positivity) he1 ha hb
  refine ⟨_,smooth_mem a b c,by exact_mod_cast h₁,?_⟩
  push_cast
  exact h₂.trans (add_le_add_right (mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg Y)) _)

end SmoothGap

/-!
## Upper bound on the exceptional proportion

For odd smooth starts below √N we can use the entire doubling interval.
Above √N we use the short-gap estimate and a geometric sum over the starts.
-/

namespace SmoothGap

open Filter Finset OMA.S_mo_468790 SmoothGap.Basic
open scoped Classical

noncomputable def window (m : ℕ) : Finset ℕ :=
  (Ico m (2*m)).filter (fun n => ∀ k ∈ Nat.smoothNumbers 6, m < k → n < k)

noncomputable def starts (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter
    (fun p => 3 ^ p.1 * 5 ^ p.2 < N)

lemma log_limit : Tendsto (fun N : ℕ => Real.logb 2 N) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop

lemma log_cube : ∀ᶠ N : ℕ in atTop, Real.logb 2 N ^ 3 ≤ Real.sqrt N := by
  have hl := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1/2)).bound
    (show (0 : ℝ) < Real.log 2 ^ 3 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl,
    eventually_ge_atTop (1:ℕ)] with N hN hn
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have h0 := Real.log_nonneg hn1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hN
  rw [Real.logb, div_pow, div_le_iff₀ (by positivity), Real.sqrt_eq_rpow, mul_comm]
  simpa using hN

lemma window_estimate (sep : Separation) {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ((window m).card : ℝ) ≤
      Real.sqrt N + Real.logb 2 N ^ (-s) * m := by
  filter_upwards [log_limit.eventually (short_gap sep hs hs2), eventually_gt_atTop (0:ℕ),
    log_limit.eventually (eventually_gt_atTop 0)] with N hg hn hl
  intro m
  by_cases h : (m : ℝ) ≤ Real.sqrt N
  · have h₁ : ((window m).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast J_card_le m
    exact (h₁.trans h).trans (le_add_of_nonneg_right (by positivity))
  have hm : 0 < (m:ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg N) (lt_of_not_ge h)
  have hnm : (N : ℝ) ≤ (m : ℝ) ^ 2 :=
    (Real.sqrt_le_iff.mp (le_of_not_ge h)).2
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hnm
  rw [Real.logb_pow] at hlog
  obtain ⟨k,hk,hkm,hle⟩ := hg m (by exact_mod_cast hm) (by simpa using hlog)
  have h₁ : ((window m).card : ℝ) ≤ ((k - m : ℕ) : ℝ) := by
    exact_mod_cast J_card_le_of_smooth m k hk hkm
  rw [Nat.cast_sub hkm.le] at h₁
  linarith [Real.sqrt_nonneg (N:ℝ)]

lemma sum_estimate (sep : Separation) {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    ∀ᶠ N : ℕ in atTop, exceptionalProportion N ≤ 7 * Real.logb 2 N ^ (1 - s) := by
  filter_upwards [window_estimate sep hs hs2, log_cube, eventually_gt_atTop (0:ℕ),
    log_limit.eventually (eventually_ge_atTop 1)] with N hJ hcube hn hl
  let L := Real.logb 2 N
  let B := ((Nat.log 2 N + 1 : ℕ) : ℝ)
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hl1 : 1 ≤ L := hl
  have hl0 : 0 < L := by linarith
  have hb : B ≤ 2 * L := by
    have ht : (Nat.log 2 N : ℝ) ≤ L := by simpa [L] using Real.natLog_le_logb N 2
    dsimp [B]; push_cast; linarith
  have hb0 : 0 ≤ B := by dsimp [B]; positivity
  have hsmall : B * B * Real.sqrt N ≤ 4 * L ^ (1 - s) * N := by
    have hpow : L⁻¹ ≤ L ^ (1 - s) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
    calc
      _ ≤ (2*L) * (2*L) * Real.sqrt N := by gcongr
      _ = 4 * L⁻¹ * (L^3 * Real.sqrt N) := by field_simp; norm_num
      _ ≤ 4 * L⁻¹ * (Real.sqrt N * Real.sqrt N) := by gcongr
      _ ≤ _ := by rw [Real.mul_self_sqrt hn0.le]; gcongr
  have hlarge : L ^ (-s) * (B * (5 / 4 * N)) ≤ 3 * L ^ (1 - s) * N := by
    calc
      _ ≤ L ^ (-s) * ((2*L) * (5 / 4 * N)) := by gcongr
      _ = (5 / 2) * L ^ (1 - s) * N := by
        rw [sub_eq_add_neg, Real.rpow_add hl0, Real.rpow_one]; ring
      _ ≤ _ := by gcongr; norm_num
  unfold exceptionalProportion
  rw [div_le_iff₀ hn0]
  have bound : (((range N).filter (· ∈ exceptional)).card : ℝ) ≤
      ∑ p ∈ starts N, ((window (3^p.1 * 5^p.2)).card : ℝ) := by
    exact_mod_cast card_le_sum N
  calc
    _ ≤ _ := bound
    _ ≤ ∑ p ∈ starts N, (Real.sqrt N + L ^ (-s) * ((3^p.1 * 5^p.2 : ℕ) : ℝ)) :=
      sum_le_sum (fun p _ => hJ _)
    _ = ((starts N).card : ℝ) * Real.sqrt N +
        L ^ (-s) * ∑ p ∈ starts N, ((3^p.1 * 5^p.2 : ℕ) : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ B * B * Real.sqrt N + L ^ (-s) * (B * (5 / 4 * N)) :=
      add_le_add (mul_le_mul_of_nonneg_right (card_P_le N) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (sum_lo_le N) (by positivity))
    _ ≤ 7 * L ^ (1-s) * N := by linarith

theorem upper (sep : Separation) {ε : ℝ} (hε : 0 < ε) (he : ε < 1) :
    ∀ᶠ N : ℕ in atTop, exceptionalProportion N ≤ Real.logb 2 N ^ (-1 + ε) := by
  let s := 2 - ε / 2
  have hs : 0 < s := by unfold s; linarith
  have hs2 : s < 2 := by unfold s; linarith
  have ha : 1 - s < -1 + ε := by unfold s; linarith
  filter_upwards [sum_estimate sep hs hs2, log_limit.eventually (absorb ha 7)]
    with N h₁ h₂ using h₁.trans h₂

end SmoothGap

/-!
## Counting disjoint exceptional intervals

Each power of five up to N/2 gives a distinct odd smooth start in (N/6,N/2].
The next smooth number is no later than twice that start.
-/

namespace SmoothGap
open Filter Finset OMA.S_mo_468790 SmoothGap.Basic
open scoped Classical

lemma triple {m : ℕ} (hm : m ∈ Nat.smoothNumbers 6) : ∃ i j k : ℕ, m = 2^i * 3^j * 5^k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases ho : Odd m
    · obtain ⟨j,k,he⟩ := odd_smooth m hm ho
      exact ⟨0,j,k,by simpa using he⟩
    have hd : 2 ∣ m := even_iff_two_dvd.mp (not_not.mp (mt Nat.not_even_iff_odd.mp ho))
    have h0 := Nat.ne_zero_of_mem_smoothNumbers hm
    obtain ⟨n,rfl⟩ := hd
    obtain ⟨i,j,k,he⟩ := ih n (by omega) (Nat.mem_smoothNumbers_of_dvd hm (dvd_mul_left _ _))
    exact ⟨i+1,j,k,by rw [he]; ring⟩

lemma triple_height {a b c N : ℕ} (h : 2^a * 3^b * 5^c ≤ N) :
    (a : ℝ) ≤ Real.logb 2 N ∧ (b : ℝ) ≤ Real.logb 2 N ∧ (c : ℝ) ≤ Real.logb 2 N := by
  have lift (i : ℕ) (hi : 2^i ≤ N) : (i : ℝ) ≤ Real.logb 2 N := by
    have hle : (i : ℝ) ≤ (Nat.log 2 N : ℝ) := by
      exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) hi
    exact hle.trans (by simpa using Real.natLog_le_logb N 2)
  have hab := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 5^c)).trans h
  exact ⟨lift a ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^b)).trans hab),
    lift b ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a)).trans hab)),
    lift c ((Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a * 3^b)).trans h))⟩

def start (N c : ℕ) : ℕ := 3 ^ Nat.log 3 (N / (2 * 5^c)) * 5^c

lemma start_injective (N : ℕ) : Function.Injective (start N) := by
  have hv (c : ℕ) : (start N c).factorization 5 = c := by
    simpa [start] using congrArg (fun x : ℕ × ℕ × ℕ => x.2.2)
      (recover 0 (Nat.log 3 (N / (2 * 5^c))) c)
  exact Function.LeftInverse.injective (g := fun n : ℕ => n.factorization 5) hv

lemma start_mem (N c : ℕ) : start N c ∈ Nat.smoothNumbers 6 := by
  simpa [start] using smooth_mem 0 (Nat.log 3 (N / (2 * 5^c))) c

lemma start_odd (N c : ℕ) : Odd (start N c) :=
  ((by decide : Odd (3:ℕ)).pow).mul ((by decide : Odd (5:ℕ)).pow)

lemma start_bounds {N c : ℕ} (hc : 2 * 5^c ≤ N) :
    2 * start N c ≤ N ∧ N < 6 * start N c := by
  let d := 2 * 5^c
  have hd : 0 < d := by unfold d; positivity
  have hq : N / d ≠ 0 := ne_of_gt (Nat.div_pos hc hd)
  have lo := (Nat.le_div_iff_mul_le hd).mp (Nat.pow_log_le_self 3 hq)
  have hi := (Nat.div_lt_iff_lt_mul hd).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (N/d))
  change _ ∧ N < 6 * (3 ^ Nat.log 3 (N / d) * 5 ^ c)
  rw [pow_succ] at hi
  constructor
  · convert lo using 1; unfold start d; ring
  · convert hi using 1; unfold d; ring

/-- For a positive smooth input, find the right endpoint by well-ordering. -/
lemma exists_after {m : ℕ} (hm : m ∈ Nat.smoothNumbers 6) :
    ∃ k ∈ Nat.smoothNumbers 6, m < k := by
  have h0 := Nat.ne_zero_of_mem_smoothNumbers hm
  exact ⟨2*m, Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt (by decide) (by decide)) hm,
    by omega⟩

noncomputable def endpoint (N c : ℕ) : ℕ := Nat.find (exists_after (start_mem N c))
noncomputable def interval (N c : ℕ) := Finset.Ico (start N c) (endpoint N c)

lemma endpoint_spec (N c : ℕ) :
    endpoint N c ∈ Nat.smoothNumbers 6 ∧ start N c < endpoint N c :=
  Nat.find_spec (exists_after (start_mem N c))

lemma endpoint_min {N c k : ℕ} (hk : k ∈ Nat.smoothNumbers 6) (h : start N c < k) :
    endpoint N c ≤ k :=
  Nat.find_min' (exists_after (start_mem N c)) ⟨hk,h⟩

lemma endpoint_le (N c : ℕ) : endpoint N c ≤ 2 * start N c := by
  have h0 := Nat.ne_zero_of_mem_smoothNumbers (start_mem N c)
  exact endpoint_min
    (Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt (by decide) (by decide)) (start_mem N c))
    (by omega)

lemma interval_subset {N c : ℕ} (hc : 2 * 5^c ≤ N) :
    interval N c ⊆ (range N).filter (· ∈ exceptional) := by
  intro n hn
  obtain ⟨ha,hb⟩ := mem_Ico.mp hn
  have hk := (endpoint_le N c).trans (start_bounds hc).1
  refine mem_filter.mpr ⟨mem_range.mpr (hb.trans_le hk), start N c, endpoint N c,
    start_mem N c, (endpoint_spec N c).1, start_odd N c, ⟨ha,hb⟩, ?_⟩
  exact fun k hsm hlt => (not_lt_of_ge (endpoint_min hsm hlt.1)) hlt.2

lemma separate_intervals (N : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (interval N i) (interval N j) := by
  rw [Finset.disjoint_left]
  intro n hi hj
  have h₁ := Finset.mem_Ico.mp hi
  have h₂ := Finset.mem_Ico.mp hj
  rcases lt_or_gt_of_ne ((start_injective N).ne hij) with h | h
  · exact (not_lt_of_ge (endpoint_min (start_mem N j) h)) (h₂.1.trans_lt h₁.2)
  · exact (not_lt_of_ge (endpoint_min (start_mem N i) h)) (h₁.1.trans_lt h₂.2)

end SmoothGap

/-!
## Lower bound on the exceptional proportion

Two smooth numbers at most N have exponent differences of size at most
log₂ N. Their logarithmic gap is therefore at least (log₂ N)^(-2-δ).
Use one disjoint interval for each of ≍ log N exponents of five.
-/

namespace SmoothGap
open Filter Finset OMA.S_mo_468790 SmoothGap.Basic
open scoped Classical

lemma log_separation (sep : Separation) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ m k : ℕ, m ∈ Nat.smoothNumbers 6 → k ∈ Nat.smoothNumbers 6 →
      m < k → k ≤ N →
      Real.logb 2 N ^ (-2-δ) ≤ Real.logb 2 k - Real.logb 2 m := by
  filter_upwards [log_limit.eventually (sep δ hδ)] with N hN
  intro m k hm hk hlt hle
  have hm0 : 0 < (m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hm)
  have hk0 : 0 < (k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hk)
  have hpos := sub_pos.mpr ((Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) hm0 hk0).mpr
    (by exact_mod_cast hlt))
  obtain ⟨a,b,c,rfl⟩ := triple hm
  obtain ⟨i,j,l,rfl⟩ := triple hk
  obtain ⟨ha,hb,hc⟩ := triple_height (hlt.le.trans hle)
  obtain ⟨hi,hj,hl⟩ := triple_height hle
  have dif (p q : ℕ) (hp : (p:ℝ) ≤ Real.logb 2 N) (hq : (q:ℝ) ≤ Real.logb 2 N) :
      |(((p : ℤ) - q : ℤ) : ℝ)| ≤ Real.logb 2 N := by
    rw [abs_le]; push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
  have hn : ((i:ℤ) - a ≠ 0 ∨ (j:ℤ) - b ≠ 0 ∨ (l:ℤ) - c ≠ 0) := by
    by_contra! hn
    obtain ⟨rfl,rfl,rfl⟩ : i=a ∧ j=b ∧ l=c := by omega
    exact lt_irrefl _ hlt
  have h := hN _ _ _ hn (dif i a hi ha) (dif j b hj hb) (dif l c hl hc)
  push_cast at h hpos ⊢
  rw [logb_smooth, logb_smooth] at hpos ⊢
  rw [← abs_of_pos hpos]
  convert h using 2
  ring

lemma interval_size (sep : Separation) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ c : ℕ, 2 * 5^c ≤ N →
      Real.logb 2 N ^ (-2-δ) * N / 12 ≤ ((interval N c).card : ℝ) := by
  filter_upwards [log_separation sep hδ, log_limit.eventually (eventually_gt_atTop 0)] with N hs hL
  intro c hc
  obtain ⟨ha,hb⟩ := start_bounds hc
  obtain ⟨hk,hlt⟩ := endpoint_spec N c
  have hsep := hs _ _ (start_mem N c) hk hlt ((endpoint_le N c).trans ha)
  have hm0 : 0 < (start N c : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers (start_mem N c))
  have hk0 : 0 < (endpoint N c : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hk)
  rw [← Real.logb_div hk0.ne' hm0.ne', show Real.logb 2 ((endpoint N c : ℝ) / start N c) = Real.log ((endpoint N c : ℝ) / start N c) / Real.log 2 from rfl,
    le_div_iff₀ (by positivity)] at hsep
  have hl := hsep.trans (Real.log_le_sub_one_of_pos (div_pos hk0 hm0))
  rw [le_sub_iff_add_le, le_div_iff₀ hm0] at hl
  have hN : (N:ℝ) ≤ 6 * start N c := by exact_mod_cast hb.le
  have hcomp : (N:ℝ) ≤ 12 * Real.log 2 * start N c := by
    nlinarith [Real.log_two_gt_d9]
  unfold interval
  rw [Nat.card_Ico, Nat.cast_sub hlt.le]
  linarith [mul_le_mul_of_nonneg_left hcomp (show 0 ≤ Real.logb 2 N ^ (-2-δ) by positivity)]

lemma eligible {N c : ℕ} (hn : 0 < N) (hl : 2 ≤ Real.logb 2 N)
    (hc : c ∈ range ⌈Real.logb 2 N / 6⌉₊) : 2 * 5^c ≤ N := by
  have hlow : (c : ℝ) < Real.logb 2 N / 6 :=
    Nat.lt_ceil.mp (mem_range.mp hc)
  have h : Real.logb 2 (2 * (5 : ℝ)^c) ≤ Real.logb 2 N := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left be_lt.le (Nat.cast_nonneg (α := ℝ) c)]
  have h' : (2 : ℝ) * 5^c ≤ (N:ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h
    exact h
  exact_mod_cast h'

lemma low_estimate (sep : Separation) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.logb 2 N ^ (-1-δ) / 72 ≤ exceptionalProportion N := by
  filter_upwards [interval_size sep hδ, log_limit.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop (0:ℕ)] with N hs hl hn
  let L := Real.logb 2 N
  have hl0 : 0 < L := lt_of_lt_of_le (by norm_num) hl
  let C := range ⌈L / 6⌉₊
  have hdis : (↑C : Set ℕ).PairwiseDisjoint (interval N) := by
    intro i _ j _ hij
    exact separate_intervals N hij
  have he : C.biUnion (interval N) ⊆ (range N).filter (· ∈ exceptional) := by
    intro k hk
    obtain ⟨i,hi,hki⟩ := mem_biUnion.mp hk
    exact interval_subset (eligible hn hl hi) hki
  have hcard := Finset.card_le_card he
  rw [card_biUnion hdis] at hcard
  have hc : L / 6 ≤ (C.card : ℝ) := by unfold C; rw [card_range]; exact Nat.le_ceil _
  unfold exceptionalProportion
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = L / 6 * (L ^ (-2-δ) * N / 12) := by
      change L ^ (-1-δ) / 72 * N = _
      rw [show -1 - δ = 1 + (-2-δ) by ring, Real.rpow_add hl0, Real.rpow_one]
      ring
    _ ≤ C.card * (L ^ (-2-δ) * N / 12) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _i ∈ C, L ^ (-2-δ) * N / 12 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ C, ((interval N i).card : ℝ) :=
      sum_le_sum fun i hi => hs i (eligible hn hl hi)
    _ ≤ _ := by exact_mod_cast hcard

theorem lower (sep : Separation) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.logb 2 N ^ (-1-ε) ≤ exceptionalProportion N := by
  have ha : -1-ε < -1-ε/2 := by linarith
  filter_upwards [low_estimate sep (half_pos hε), log_limit.eventually (absorb ha 72)]
    with N h₁ h₂
  exact le_trans (by rw [le_div_iff₀ (by norm_num)]; rw [mul_comm]; exact h₂) h₁

end SmoothGap

/-! ## Matching logarithmic exponents for the exceptional proportion -/

namespace SmoothGap
open Filter OMA.S_mo_468790

theorem separation : Separation := separation_of_box log_box

/-- The exceptional proportion has order (log₂ N)^(-1+o(1)).
The threshold can depend on ε. No leading constant is asserted. -/
theorem rate (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.logb 2 N ^ (-1 - ε) ≤ exceptionalProportion N ∧
      exceptionalProportion N ≤ Real.logb 2 N ^ (-1 + ε) := by
  let η := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [lower separation hε, upper separation hη hη1,
    log_limit.eventually (eventually_ge_atTop 1)] with N hlo hhi hl
  exact ⟨hlo, hhi.trans (Real.rpow_le_rpow_of_exponent_le hl
    (add_le_add_right (min_le_left ε (1/2)) _))⟩

/-- The requested limit follows by taking ε = 1/2 in the estimate above. -/
theorem density_from_rate : Tendsto exceptionalProportion atTop (nhds 0) := by
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp log_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with N
    unfold exceptionalProportion
    positivity
  · filter_upwards [rate (1/2) (by norm_num)] with N h
    simpa only [Function.comp_apply, show (-1:ℝ) + 1/2 = -(1/2) by norm_num] using h.2

end SmoothGap

/-! ## The limiting logarithmic exponent -/

namespace SmoothGap
open Filter OMA.S_mo_468790

/-- The exponent in the power of log₂ N has a limit. -/
theorem log_ratio :
    Tendsto (fun N : ℕ => Real.log (exceptionalProportion N) / Real.log (Real.logb 2 N))
      atTop (nhds (-1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [rate (ε/2) (half_pos hε),
    log_limit.eventually (eventually_gt_atTop 1)] with N h hL
  have h0 := zero_lt_one.trans hL
  have hlog := Real.log_pos hL
  have hlo := Real.log_le_log (by positivity) h.1
  have hhi := Real.log_le_log (lt_of_lt_of_le (by positivity) h.1) h.2
  rw [Real.log_rpow h0] at hlo hhi
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog]
    nlinarith

/-- Equivalently, use natural logarithms throughout. -/
theorem log_ratio_natural :
    Tendsto (fun N : ℕ => Real.log (exceptionalProportion N) / Real.log (Real.log N))
      atTop (nhds (-1)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hc : Tendsto (fun N : ℕ => Real.log (Real.log 2) / Real.log (Real.log N))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog
  have hm := log_ratio.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hc)
  rw [sub_zero, mul_one] at hm
  apply hm.congr'
  filter_upwards [log_limit.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_gt_atTop 0), eventually_gt_atTop (1:ℕ)] with N hL hln hn
  have h2 : 0 < Real.log 2 := by positivity
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have he : Real.log (Real.logb 2 N) = Real.log (Real.log N) - Real.log (Real.log 2) :=
    Real.log_div (Real.log_pos hN).ne' h2.ne'
  have hne := (Real.log_pos hL).ne'
  rw [show 1 - Real.log (Real.log 2) / Real.log (Real.log N) =
    Real.log (Real.logb 2 N) / Real.log (Real.log N) by rw [he, sub_div, div_self hln.ne']]
  field_simp

end SmoothGap

namespace OMA.S_mo_468790

theorem main : Filter.Tendsto exceptionalProportion Filter.atTop (nhds 0) :=
  SmoothGap.density_from_rate

end OMA.S_mo_468790

/-!
# The MathOverflow formulation with an increasing enumeration

Start from products and consecutive *indices* and count in [1, N].
This file checks the translation in both directions, proves existence of
the required enumeration and gives the original conclusion for every
such enumeration. It uses the density theorem proved above.
-/

open Filter OMA.S_mo_468790
open scoped Classical

namespace SourceQuestion

/-- All products of powers of 2, 3 and 5 with nonnegative integer exponents, including 1. -/
def products : Set ℕ :=
  {m | ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c}

/-- The integers in consecutive half-open intervals whose first term is odd. -/
def windows (s : ℕ → ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, Odd (s k) ∧ s k ≤ n ∧ n < s (k+1)}

theorem products_eq : products = Nat.smoothNumbers 6 := by
  ext m
  constructor
  · rintro ⟨a,b,c,rfl⟩
    exact SmoothGap.Basic.smooth_mem a b c
  · exact SmoothGap.triple

/-- Powers of two guarantee that the sequence has no last term. -/
theorem enumerated : ∃ s : ℕ → ℕ, StrictMono s ∧ Set.range s = products := by
  have hinf : products.Infinite := by
    refine (Set.infinite_range_of_injective
      (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective).mono ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨a,0,0,by simp⟩
  have h : (Set.ofPred (fun m => m ∈ products)).Infinite := hinf
  exact ⟨Nat.nth (fun m => m ∈ products), Nat.nth_strictMono h,
    Nat.range_nth_of_infinite h⟩

theorem intervals_match {s : ℕ → ℕ} (hs : StrictMono s) (hr : Set.range s = products) :
    windows s = exceptional := by
  rw [products_eq] at hr
  have mem (k : ℕ) : s k ∈ Nat.smoothNumbers 6 := hr ▸ Set.mem_range_self k
  ext n
  constructor
  · rintro ⟨k,ho,hlo,hhi⟩
    refine ⟨s k, s (k+1), mem k, mem (k+1), ho, ⟨hlo,hhi⟩, ?_⟩
    intro m hm hinter
    rw [← hr] at hm
    obtain ⟨j,rfl⟩ := hm
    have h₁ := hs.lt_iff_lt.mp hinter.1
    have h₂ := hs.lt_iff_lt.mp hinter.2
    omega
  · rintro ⟨lo,hi,hl,hh,ho,⟨hlow,hhigh⟩,hempty⟩
    rw [← hr] at hl hh
    obtain ⟨i,rfl⟩ := hl
    obtain ⟨j,rfl⟩ := hh
    have hij := hs.lt_iff_lt.mp (hlow.trans_lt hhigh)
    have hnext : j = i + 1 := by
      by_contra hne
      exact hempty (s (i+1)) (mem _) ⟨hs (by omega), hs (by omega)⟩
    exact ⟨i,ho,hlow,hnext ▸ hhigh⟩

/-- Fraction of the first `N` positive integers in the chosen intervals. -/
noncomputable def proportion (s : ℕ → ℕ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter (· ∈ windows s)).card : ℝ) / N

theorem shift {s : ℕ → ℕ} (hs : StrictMono s) (hr : Set.range s = products)
    (N : ℕ) (hN : 0 < N) :
    proportion s N = exceptionalProportion (N+1) * (1 + 1 / (N:ℝ)) := by
  have hzero : 0 ∉ exceptional := by
    rintro ⟨a,b,ha,_,_,⟨hle,_⟩,_⟩
    exact Nat.ne_zero_of_mem_smoothNumbers ha (by omega)
  have hsets : (Finset.Icc 1 N).filter (· ∈ windows s) =
      (Finset.range (N+1)).filter (· ∈ exceptional) := by
    rw [intervals_match hs hr]
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    by_cases hz : m = 0
    · simp [hz, hzero]
    · exact and_congr (by omega) Iff.rfl
  unfold proportion exceptionalProportion
  rw [hsets, Nat.cast_add, Nat.cast_one]
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  field_simp

/-- The question expressed only with products, indices and the first N positive integers. -/
theorem density_zero (s : ℕ → ℕ) (hs : StrictMono s) (hr : Set.range s = products) :
    Tendsto (proportion s) atTop (nhds 0) := by
  have h₁ := OMA.S_mo_468790.main.comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun N : ℕ => 1 + 1 / (N:ℝ)) atTop (nhds (1 + (0:ℝ))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h := h₁.mul h₂
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (shift hs hr N hN).symm

end SourceQuestion
