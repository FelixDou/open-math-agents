import ExceptionalGaps

/-!
# The MathOverflow formulation with an increasing enumeration

Start from products and consecutive *indices* and count in [1, N].
This file checks the translation in both directions, proves existence of
the required enumeration and gives the original conclusion for every
such enumeration. It imports the filled proof without a placeholder.
-/

open Filter OMA.S_mo_468790
open scoped Classical

namespace SourceQuestion

def products : Set ℕ :=
  {m | ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c}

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

#print axioms SourceQuestion.products_eq
#print axioms SourceQuestion.enumerated
#print axioms SourceQuestion.intervals_match
#print axioms SourceQuestion.shift
#print axioms SourceQuestion.density_zero
