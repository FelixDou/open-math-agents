import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H1_R1

-- Credit: @FelixDou

/- Use the inclusion algebra on subfields of a fixed algebraic closure. -/
local instance (priority := 2000) igFldAlgebra {R' K L : Type*}
    [Field K] [Field L] [Algebra K L] (S : IntermediateField K L)
    [CommSemiring R'] [SMul R' K] [Algebra R' L] [IsScalarTower R' K L] : Algebra R' S :=
  S.algebra'

/- # Evaluating a finite system of edge weights in an abelian group

For a directed edge from a to b, the contribution of a potential k is
k(a)⁻¹ k(b). Taking the product with exponents prescribed by the edge
weights leaves only the boundary. This is the identity used to correct
a projective lift by a solution of linear equations.
-/

namespace GaloisLift

theorem pow_mod_period {N : Type} [Group N] {p : ℕ} {x : N} (hp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  rw [← pow_mod_orderOf, Nat.mod_mod_of_dvd n (orderOf_dvd_of_pow_eq_one hp),
    pow_mod_orderOf]

theorem valpow_add {N : Type} [Group N] {p : ℕ} [NeZero p] {x : N} (hp : x ^ p = 1)
    (a b : ZMod p) : x ^ (a+b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, pow_mod_period hp, pow_add]

theorem valpow_sum {N I : Type} [CommGroup N] {p : ℕ} [NeZero p] {x : N}
    (hp : x ^ p = 1) (u : I → ZMod p) (s : Finset I) :
    (∏ i ∈ s, x ^ (u i).val) = x ^ (∑ i ∈ s, u i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, valpow_add hp]

theorem valpow_sub {N : Type} [CommGroup N] {p : ℕ} [NeZero p] {x : N} (hp : x ^ p = 1)
    (a b : ZMod p) : x ^ (a-b).val = (x ^ b.val)⁻¹ * x ^ a.val := by
  rw [eq_inv_mul_iff_mul_eq, ← valpow_add hp, add_sub_cancel]

theorem potential_boundary {N S : Type} [CommGroup N] [Fintype S] [DecidableEq S] [One S]
    {p : ℕ} [NeZero p] (hp : ∀ x : N, x ^ p = 1)
    (k : S → N) (w : S → S → ZMod p) (t : S)
    (hb : ∀ b : S, (∑ a, w a b) - (∑ a, w b a) =
      (if b = t then 1 else 0) - (if b = 1 then 1 else 0)) :
    (∏ a, ∏ b, ((k a)⁻¹ * k b) ^ (w a b).val) = (k 1)⁻¹ * k t := by
  simp_rw [mul_pow, inv_pow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [Finset.prod_comm (f := fun a b => k b ^ (w a b).val)]
  simp_rw [valpow_sum (hp _)]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp_rw [← valpow_sub (hp _), hb, valpow_sub (hp _)]
  have hj (s : S) : (∏ i : S, k i ^ (if i = s then (1 : ZMod p) else 0).val) = k s := by
    rw [Finset.prod_eq_single s]
    · rw [if_pos rfl, ZMod.val_one_eq_one_mod, pow_mod_period (hp _), pow_one]
    · intro b _ h
      simp [h]
    · simp
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hj, hj]

end GaloisLift

/- # Finite Ramsey theorem for simultaneous subset colorings -/

namespace PrimeLift
open Finset

def Ramsey (C : Type) (k : ℕ) : Prop :=
  ∀ m, ∃ n : ℕ, ∀ {I : Type} (s : Finset I), n ≤ s.card → ∀ f : Finset I → C,
    ∃ t ⊆ s, t.card = m ∧ ∃ c : C, ∀ a ⊆ t, a.card = k → f a = c

variable {C : Type} {k : ℕ}

theorem Ramsey.focus (h : Ramsey C k) (m : ℕ) :
    ∃ n : ℕ, ∀ {I : Type} (s : Finset I), n ≤ s.card → ∀ f : Finset I → C,
      ∃ t ⊆ s, t.card = m ∧ ∃ g : I → C, ∀ a ⊆ t, a.card = k+1 → ∃ i ∈ a, f a = g i := by
  classical
  induction m with
  | zero =>
    refine ⟨0, fun {_} s _ f => ⟨∅,empty_subset _,rfl,fun _ => f ∅,?_⟩⟩
    intro a ha hc
    rw [subset_empty.mp ha,card_empty] at hc
    omega
  | succ m ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨n,hn⟩ := h r
    refine ⟨n+1,?_⟩
    intro I s hs f
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨u,hu,he,c,hc⟩ := hn (s.erase x) (by rw [card_erase_of_mem hx]; omega)
      (fun a => f (insert x a))
    obtain ⟨v,hv,hm,g,hg⟩ := hr u he.ge f
    have hnv : x ∉ v := fun h => notMem_erase x s (hu (hv h))
    refine ⟨insert x v,insert_subset hx (hv.trans (hu.trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hnv,hm], fun i => if i = x then c else g i, ?_⟩
    intro a ha hcard
    by_cases hxa : x ∈ a
    · refine ⟨x,hxa,?_⟩
      have he' : a.erase x ⊆ v := by simpa [hnv] using erase_subset_erase x ha
      dsimp only; rw [if_pos rfl,← hc _ (he'.trans hv) (by rw [card_erase_of_mem hxa,hcard]; omega)]
      rw [insert_erase hxa]
    · obtain ⟨i,hi,he'⟩ := hg a ((subset_insert_iff_of_notMem hxa).mp ha) hcard
      exact ⟨i,hi,by dsimp only; rw [if_neg (show i ≠ x from fun eq => hxa (eq ▸ hi)),he']⟩

theorem ramsey (C : Type) [Finite C] (k : ℕ) : Ramsey C k := by
  classical
  let : Fintype C := Fintype.ofFinite C
  induction k with
  | zero =>
    intro m
    refine ⟨m,?_⟩
    intro I s h f
    obtain ⟨a,ha,he⟩ := exists_subset_card_eq h
    exact ⟨a,ha,he,f ∅,fun b _ hb => congrArg f (card_eq_zero.mp hb)⟩
  | succ k ih =>
    intro m
    obtain ⟨n,hn⟩ := ih.focus (Fintype.card C * m)
    refine ⟨n,?_⟩
    intro I s hs f
    obtain ⟨t,ht,he,g,hg⟩ := hn s hs f
    have hm : (univ : Finset C).card * m ≤ t.card := by rw [card_univ,he]
    obtain ⟨c,_,hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := g) (fun _ _ => mem_univ _) ⟨f ∅,mem_univ _⟩ hm
    obtain ⟨u,hu,he'⟩ := exists_subset_card_eq hc
    have hu' : u ⊆ t := hu.trans (filter_subset _ _)
    refine ⟨u,hu'.trans ht,he',c,?_⟩
    intro a ha hc'
    obtain ⟨i,hi,h⟩ := hg a (ha.trans hu') hc'
    exact h.trans (mem_filter.mp (hu (ha hi))).2

theorem simultaneous (C : Type) [Finite C] (k m : ℕ) :
    ∃ n : ℕ, ∀ {I : Type} (s : Finset I), n ≤ s.card → ∀ f : Finset I → C,
      ∃ t ⊆ s, t.card = m ∧
        ∀ a ⊆ t, ∀ b ⊆ t, a.card = b.card → a.card ≤ k → f a = f b := by
  induction k generalizing m with
  | zero =>
    refine ⟨m,?_⟩
    intro I s h f
    obtain ⟨a,ha,he⟩ := exists_subset_card_eq h
    refine ⟨a,ha,he,?_⟩
    intro b _ c _ hbc hb
    rw [card_eq_zero.mp (by omega : b.card = 0),card_eq_zero.mp (by omega : c.card = 0)]
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih m
    obtain ⟨n,hn⟩ := ramsey C (k+1) r
    refine ⟨n,?_⟩
    intro I s hs f
    obtain ⟨u,hu,he,c,hc⟩ := hn s hs f
    obtain ⟨t,ht,hm,hf⟩ := hr u he.ge f
    refine ⟨t,ht.trans hu,hm,?_⟩
    intro a ha b hb h hle
    by_cases hk : a.card ≤ k
    · exact hf a ha b hb h hk
    · exact (hc a (ha.trans ht) (by omega)).trans (hc b (hb.trans ht) (by omega)).symm

end PrimeLift

/- # Bounded degree on Boolean choices -/

namespace PrimeLift
open Finset

variable {I R M : Type} [DecidableEq I]

/-- Finite sums of functions supported on supersets of at most k points. -/
inductive Low [AddCommMonoid R] (k : ℕ) : (Finset I → R) → Prop
  | term (t : Finset I) (h : t.card ≤ k) (r : R) :
      Low k (fun s => if t ⊆ s then r else 0)
  | add {f g : Finset I → R} : Low k f → Low k g → Low k (fun s => f s + g s)

namespace Low

variable {k l : ℕ}

section Additive
variable [AddCommMonoid R] {f g : Finset I → R}

theorem const (k : ℕ) (x : R) : Low k (fun _ : Finset I => x) := by
  simpa using term (k := k) (∅ : Finset I) (by simp) x

theorem mono (h : Low k f) (hk : k ≤ l) : Low l f := by
  induction h with
  | term t ht r => exact term t (ht.trans hk) r
  | add _ _ a b => exact add a b

theorem sum {J : Type} {s : Finset J} {u : J → Finset I → R}
    (h : ∀ j ∈ s, Low k (u j)) : Low k (fun a => ∑ j ∈ s, u j a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (I := I) k (0 : R)
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact add (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem map [AddCommMonoid M] (h : Low k f) (u : R →+ M) :
    Low k (fun s => u (f s)) := by
  induction h with
  | term t ht r => simpa only [apply_ite u,map_zero] using term t ht (u r)
  | add _ _ a b => simp only [map_add]; exact add a b

end Additive

section Ring
variable [Ring R] {f g : Finset I → R}

theorem mul (hf : Low k f) (hg : Low l g) : Low (k+l) (fun s => f s * g s) := by
  induction hf with
  | term t ht r =>
    induction hg with
    | term u hu a =>
      have htu : (t ∪ u).card ≤ k+l := (card_union_le _ _).trans (Nat.add_le_add ht hu)
      convert term (t ∪ u) htu (r*a) using 1
      ext s
      by_cases h : t ⊆ s <;> by_cases h' : u ⊆ s <;> simp [union_subset_iff,h,h']
    | add _ _ a b => simp only [mul_add]; exact add a b
  | add _ _ a b => simp only [add_mul]; exact add a b

theorem pow (hf : Low k f) (n : ℕ) : Low (n*k) (fun s => f s ^ n) := by
  induction n with
  | zero => simpa using const (I := I) 0 (1 : R)
  | succ n h =>
    simp only [pow_succ,Nat.succ_mul]
    exact h.mul hf

theorem sub (hf : Low k f) (hg : Low k g) : Low k (fun s => f s - g s) := by
  simp only [sub_eq_add_neg]
  exact add hf (hg.map (AddMonoidHom.mk' (fun x : R => -x) (fun _ _ => neg_add ..)))

theorem switch (i : I) (a b : R) :
    Low 1 (fun s : Finset I => if i ∈ s then a else b) := by
  convert add (term {i} (by simp) (a-b)) (const (I := I) 1 b) using 1
  ext s
  simp only [singleton_subset_iff]
  split <;> simp

end Ring

end Low
end PrimeLift

/- # The alternating difference on a prime power of variables -/

namespace PrimeLift
open Finset

variable {I V : Type} [AddCommGroup V]

def diff (f : Finset I → V) (s : Finset I) : V :=
  ∑ t ∈ s.powerset, (-1:ℤ)^t.card • f t

theorem diff_const (x : V) {s : Finset I} (hs : s.Nonempty) :
    diff (fun _ => x) s = 0 := by
  rw [diff,← Finset.sum_smul, sum_powerset_neg_one_pow_card_of_nonempty hs,zero_smul]

theorem diff_sub (f g : Finset I → V) (s : Finset I) :
    diff (fun a => f a - g a) s = diff f s - diff g s := by
  simp only [diff,smul_sub,sum_sub_distrib]

theorem diff_apply {J : Type} (f : Finset I → J → V) (s : Finset I) (j : J) :
    diff f s j = diff (fun a => f a j) s := by
  simp only [diff,Finset.sum_apply,Pi.smul_apply]

theorem Low.diff_eq_zero [DecidableEq I] {k : ℕ} {f : Finset I → V}
    (h : Low k f) {s : Finset I} (hs : k < s.card) : diff f s = 0 := by
  induction h with
  | add h g a b =>
    simp only [diff,smul_add,sum_add_distrib] at *
    rw [a,b,add_zero]
  | term t ht v =>
    obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (ht.trans_lt hs)
    unfold diff
    rw [← insert_erase hi]
    rw [sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
    apply Finset.sum_eq_zero
    intro u hu
    have hni := notMem_mono (mem_powerset.mp hu) (notMem_erase i s)
    simp [card_insert_of_notMem hni,subset_insert_iff_of_notMem hn,pow_succ]
    split <;> simp

theorem prime_power_difference {p n : ℕ} (hp : p.Prime)
    (hv : ∀ x : V, p • x = 0) {s : Finset I} (hs : s.card = p^n)
    (f : Finset I → V)
    (h : ∀ a ⊆ s, ∀ b ⊆ s, a.card = b.card → f a = f b)
    (hz : diff f s = 0) : f s = f ∅ := by
  classical
  let g (a : Finset I) := (-1:ℤ)^a.card • (f a - f s)
  have hpos : 0 < s.card := hs.symm ▸ pow_pos hp.pos n
  have he : ∑ a ∈ s.powerset, g a = 0 :=
    (diff_sub f (fun _ => f s) s).trans (by rw [hz,diff_const _ (card_pos.mp hpos),sub_zero])
  have ex (i : ℕ) : ∃ v : V, ∀ a ⊆ s, a.card = i → g a = v := by
    by_cases hi : i ≤ s.card
    · obtain ⟨t,ht,he⟩ := exists_subset_card_eq hi
      exact ⟨g t,fun a ha ha' => by
        unfold g
        rw [ha',he,h a ha t ht (ha'.trans he.symm)]⟩
    · exact ⟨0,fun a ha he => (hi (he ▸ card_le_card ha)).elim⟩
  choose v hv' using ex
  have he' : ∑ i ∈ range (s.card+1), s.card.choose i • v i = 0 := by
    rw [← sum_powerset_apply_card]
    exact (sum_congr rfl fun a ha => (hv' a.card a (mem_powerset.mp ha) rfl).symm).trans he
  rw [sum_eq_single 0] at he'
  · rw [Nat.choose_zero_right,one_smul,← hv' 0 ∅ (empty_subset _) rfl] at he'
    simpa [g,sub_eq_zero,eq_comm] using he'
  · intro i _ hn
    by_cases hi : i = s.card
    · rw [hi,← hv' _ s (Subset.refl _) rfl]
      simp [g]
    · rw [hs]
      obtain ⟨a,ha⟩ := hp.dvd_choose_pow (n := n) hn (hi ∘ (·.trans hs.symm))
      rw [ha,Nat.mul_comm,mul_smul,hv,smul_zero]
  · simp

end PrimeLift

/- # Finite differences of functions on a finite p-group -/

namespace PrimeLift
open RegularWreathProduct
open scoped commutatorElement

variable {P : Type} [Group P] {p : ℕ} [Fact p.Prime]

abbrev Table (p : ℕ) (P : Type) [Group P] := Multiplicative (ZMod p) ≀ᵣ P

def row (f : P → ZMod p) : Table p P := ⟨fun x => Multiplicative.ofAdd (f x), 1⟩

theorem row_commutator (f : P → ZMod p) (a : P) :
    ⁅row f, inl a⁻¹⁆ = row (fun x => f x - f (a*x)) := by
  apply RegularWreathProduct.ext
  · funext x
    simp [commutatorElement_def,row,sub_eq_add_neg]
  · simp [commutatorElement_def,row]

theorem table_nilpotent [Finite P] (h : IsPGroup p P) : Group.IsNilpotent (Table p P) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp h
  apply IsPGroup.isNilpotent (p := p)
  apply IsPGroup.iff_card.mpr
  refine ⟨Nat.card P + n, ?_⟩
  rw [RegularWreathProduct.card, pow_add]
  have hp : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_congr Multiplicative.ofAdd.symm).trans (Nat.card_zmod p)
  rw [hp,hn]

theorem shift_depth {n : ℕ} {f : P → ZMod p}
    (h : row f ∈ (⊤ : Subgroup (Table p P)).lowerCentralSeries n) (a : P) :
    row (fun x => f x - f (a*x)) ∈ (⊤ : Subgroup (Table p P)).lowerCentralSeries (n+1) := by
  rw [← row_commutator, Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mem_commutator h (Subgroup.mem_top _)

end PrimeLift

/- # A uniform degree bound for words in finite p-groups -/

namespace PrimeLift

/-- The group of all word maps on the indicated alphabet. -/
def words (P I : Type) [Group P] : Subgroup ((I → P) → P) :=
  Subgroup.closure (Set.range fun i : I => fun x : I → P => x i)

variable {I P : Type} [DecidableEq I] [Group P] {p : ℕ} [Fact p.Prime]

def toggle (x y : I → P) (s : Finset I) (i : I) : P :=
  if i ∈ s then x i else y i

theorem prefix_degree {k : ℕ} {f : P → ZMod p} {w : Finset I → P} (i : I) (a b : P)
    (h : Low (k+1) (fun s => f (w s)))
    (hd : ∀ z, Low k (fun s => f (w s) - f (z * w s))) :
    Low (k+1) (fun s => f ((if i ∈ s then a else b) * w s)) := by
  have ha := (hd a).mul (Low.switch i 1 0)
  have hb := (hd b).mul (Low.switch i 0 1)
  convert h.sub (ha.add hb) using 1
  funext s
  by_cases hs : i ∈ s <;> simp [hs]

theorem word_degree_aux (x y : I → P) (k n : ℕ)
    (he : (⊤ : Subgroup (Table p P)).lowerCentralSeries (n+k) = ⊥)
    (f : P → ZMod p) (hf : row f ∈ (⊤ : Subgroup (Table p P)).lowerCentralSeries n)
    {w : (I → P) → P} (hw : w ∈ words P I) :
    Low k (fun s => f (w (toggle x y s))) := by
  induction k generalizing n f w with
  | zero =>
    rw [Nat.add_zero] at he
    rw [he,Subgroup.mem_bot] at hf
    have hz (a : P) : f a = 0 := congrArg (fun z : Table p P => z.left a) hf
    simp only [hz]
    exact Low.const _ _
  | succ k ih =>
    have hd {u : (I → P) → P} (hu : u ∈ words P I) (a : P) :
        Low k (fun s => f (u (toggle x y s)) - f (a * u (toggle x y s))) :=
      ih (n+1) (by rwa [show n+1+k = n+(k+1) by omega]) _ (shift_depth hf a) hu
    induction hw using Subgroup.closure_induction_left with
    | one => exact Low.const _ (f 1)
    | mul_left a ha u hu h =>
      obtain ⟨i,rfl⟩ := ha
      exact prefix_degree i (x i) (y i) h (hd hu)
    | inv_mul_cancel a ha u hu h =>
      obtain ⟨i,rfl⟩ := ha
      have ht (s : Finset I) : (toggle x y s i)⁻¹ =
          if i ∈ s then (x i)⁻¹ else (y i)⁻¹ := by simp [toggle,apply_ite Inv.inv]
      simp only [Pi.mul_apply, Pi.inv_apply, ht]
      exact prefix_degree i (x i)⁻¹ (y i)⁻¹ h (hd hu)

/-- Independent of the word length, the number of letters and the
assignment of the two possible values to each letter. -/
theorem word_degree [Finite P] (hp : IsPGroup p P) :
    ∃ k : ℕ, ∀ {J : Type} [DecidableEq J] (x y : J → P) (w : words P J)
      (f : P → ZMod p), Low k (fun s : Finset J => f (w.val (toggle x y s))) := by
  obtain ⟨k,hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (table_nilpotent hp)
  refine ⟨k,fun {_} _ x y w f => word_degree_aux x y k 0 (by rwa [Nat.zero_add])
    f (by simp) w.property⟩

end PrimeLift

/- # Removing a homogeneous block of variables -/

namespace PrimeLift
open Finset

variable {I P C U B V : Type} [DecidableEq I] {m : ℕ}

/-- A function cannot detect a homogeneous block of this size. -/
def Erases (m : ℕ) (f : (I → P) → C) : Prop :=
  ∀ x y : I → P, ∀ s : Finset I, s.card = m →
    (∀ a ⊆ s, ∀ b ⊆ s, a.card = b.card → f (toggle x y a) = f (toggle x y b)) →
    f (toggle x y s) = f y

theorem Erases.of_separating_family {f : (I → P) → C} (observe : B → C → U)
    (he : ∀ a b, (∀ i, observe i a = observe i b) → a = b)
    (h : ∀ i, Erases m (fun v => observe i (f v))) : Erases m f := by
  intro x y s hs hxy
  exact he _ _ fun i => h i x y s hs (fun a ha b hb hab => congrArg (observe i) (hxy a ha b hb hab))

theorem Erases.pair {f : (I → P) → C} {g : (I → P) → U} (hf : Erases m f)
    (hg : Erases m g) : Erases m (fun v => (f v,g v)) := by
  intro x y s hs h
  exact Prod.ext (hf x y s hs fun a ha b hb he => congrArg Prod.fst (h a ha b hb he))
    (hg x y s hs fun a ha b hb he => congrArg Prod.snd (h a ha b hb he))

theorem Erases.pi {f : (I → P) → B → C}
    (h : ∀ i, Erases m (fun v => f v i)) : Erases m f :=
  of_separating_family (fun i f => f i) (fun _ _ h => funext h) h

def put (s : Finset I) (a : P) (v : I → P) (i : I) : P := if i ∈ s then a else v i

theorem Erases.put {f : (I → P) → C} (hf : Erases m f) (s : Finset I) (a : P) :
    Erases m (fun v => f (PrimeLift.put s a v)) := by
  intro x y t ht h
  have he (u) : toggle (PrimeLift.put s a x) (PrimeLift.put s a y) u =
      PrimeLift.put s a (toggle x y u) := by
    ext i
    by_cases hi : i ∈ s <;> simp [toggle,PrimeLift.put,hi]
  dsimp only; rw [← he]
  apply hf _ _ _ ht
  intro u hu v hv huv
  rw [he,he]
  exact h u hu v hv huv

theorem Erases.of_difference [AddCommGroup V] {p n : ℕ} (hp : p.Prime)
    (hv : ∀ x : V, p • x = 0) (f : (I → P) → V)
    (h : ∀ x y : I → P, ∀ s : Finset I, s.card = p^n →
      diff (fun t => f (toggle x y t)) s = 0) : Erases (p^n) f := by
  intro x y s hs he
  have hd := prime_power_difference hp hv hs (fun t => f (toggle x y t)) he (h x y s hs)
  have e : toggle x y ∅ = y := by ext; simp [toggle]
  exact hd.trans (congrArg f e)

theorem words_erase [Group P] [Finite P] {p n k : ℕ} [hp : Fact p.Prime]
    (h : ∀ {J : Type} [DecidableEq J] (x y : J → P) (w : words P J)
      (f : P → ZMod p), Low k (fun s : Finset J => f (w.val (toggle x y s))))
    (hk : k < p^n) (w : words P I) : Erases (p^n) w.val := by
  classical
  apply Erases.of_separating_family (fun f : P → ZMod p => f)
  · intro a b hab
    by_contra hn
    have h' := hab (fun c => if a = c then 1 else 0)
    simp [hn] at h'
  · intro f
    apply Erases.of_difference hp.out (fun x => by simp [nsmul_eq_mul])
    intro x y s hs
    exact (h x y w f).diff_eq_zero (hs.symm ▸ hk)

end PrimeLift

/- # A homogeneous block disjoint from a prescribed reserve -/

namespace PrimeLift
open Finset

variable {I P C U B : Type} [DecidableEq I] [One P]

def On (s : Finset I) (v : I → P) : Prop := ∀ i ∉ s, v i = 1

omit [DecidableEq I] in
theorem On.mono {s r : Finset I} {v : I → P} (hv : On s v) (hs : s ⊆ r) : On r v :=
  fun i hi => hv i (notMem_mono hs hi)

theorem put_one {s r : Finset I} {v : I → P} (hv : On r v) (hd : Disjoint s r) :
    put s 1 v = v := by
  ext i
  by_cases h : i ∈ s
  · rw [put, if_pos h, hv i (disjoint_left.mp hd h)]
  · exact if_neg h

omit [One P] in
theorem Erases.insert_value {m : ℕ} {f : (I → P) → C} (hf : Erases m f) (x : P) (v : I → P)
    {s : Finset I} (hs : s.card = m)
    (h : ∀ a ⊆ s, ∀ b ⊆ s, a.card = b.card → f (PrimeLift.put a x v) = f (PrimeLift.put b x v)) :
    f (PrimeLift.put s x v) = f v :=
  hf (fun _ => x) v s hs h

theorem reserve (P C U B : Type) [One P] [Finite P] [Finite C] [Finite U] [Finite B]
    (r m : ℕ) :
    ∃ n : ℕ, ∀ {I : Type} [DecidableEq I] (s R : Finset I), n ≤ s.card → R.card = r →
      ∀ (f : (I → P) → C) (w : I → B → (I → P) → U),
      Erases m f → (∀ i b, Erases m (w i b)) →
      ∃ A ⊆ s, A.card = m ∧ ∀ x : P, ∀ v : I → P, On R v →
        f (put A x v) = f v ∧ ∀ i ∈ R, ∀ b, w i b (put A x v) = w i b v := by
  classical
  obtain ⟨n,hn⟩ := simultaneous (P → (Fin r → P) → C × (Fin r → B → U)) m m
  refine ⟨n,?_⟩
  intro I _ s R hs hr f w hf hw
  let e : R ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using hr)
  let extv (y : Fin r → P) (i : I) := if hi : i ∈ R then y (e ⟨i,hi⟩) else 1
  let c (t : Finset I) (x : P) (y : Fin r → P) :=
    (f (put t x (extv y)),fun j b => w (e.symm j).val b (put t x (extv y)))
  obtain ⟨A,hA,hm,hc⟩ := hn s hs c
  refine ⟨A,hA,hm,?_⟩
  intro x v hv
  let y (j) := v (e.symm j).val
  have ey : extv y = v := by
    ext i
    by_cases h : i ∈ R
    · simp [extv,y,h]
    · simp [extv,h,hv i h]
  have he (a) (ha : a ⊆ A) (b) (hb : b ⊆ A) (hab : a.card = b.card) :
      (f (put a x v),fun j t => w (e.symm j).val t (put a x v)) =
      (f (put b x v),fun j t => w (e.symm j).val t (put b x v)) := by
    have h := congrFun (congrFun (hc a ha b hb hab ((card_le_card ha).trans_eq hm)) x) y
    simpa only [c,ey] using h
  constructor
  · exact hf.insert_value x v hm fun a ha b hb hab => congrArg Prod.fst (he a ha b hb hab)
  · intro i hi t
    apply (hw i t).insert_value x v hm
    intro a ha b hb hab
    simpa only [Equiv.symm_apply_apply] using
      congrFun (congrFun (congrArg Prod.snd (he a ha b hb hab)) (e ⟨i,hi⟩)) t

end PrimeLift

/- # Repeating each variable on a disjoint block -/

namespace PrimeLift
open Finset

structure Layout {I : Type} (J P : Type) [One P] (s : Finset I) (m : ℕ) where
  block : J → Finset I
  assign : (J → P) → I → P
  sub : ∀ j, block j ⊆ s
  size : ∀ j, (block j).card = m
  disjoint : Pairwise (Function.onFun Disjoint block)
  fill : ∀ x j i, i ∈ block j → assign x i = x j
  blank : ∀ x i, (∀ j, i ∉ block j) → assign x i = 1

namespace Layout

variable {I J P : Type} [One P] {s R : Finset I} {d m : ℕ}

theorem support (L : Layout J P s m) (x : J → P) : On s (L.assign x) :=
  fun i hi => L.blank x i (fun j => notMem_mono (L.sub j) hi)

theorem trivial (L : Layout J P s m) : L.assign 1 = 1 := by
  ext i
  by_cases h : ∃ j, i ∈ L.block j
  · obtain ⟨j,hj⟩ := h
    exact L.fill 1 j i hj
  · exact L.blank 1 i (not_exists.mp h)

def empty (P : Type) [One P] (s : Finset I) (m : ℕ) : Layout (Fin 0) P s m where
  block := fun j => j.elim0
  assign := fun _ => 1
  sub := fun j => j.elim0
  size := fun j => j.elim0
  disjoint := fun {j} => j.elim0
  fill := fun _ j => j.elim0
  blank := fun _ _ _ => rfl

variable [DecidableEq I]

def prepend (L : Layout (Fin d) P R m) {A : Finset I} (ha : A.card = m)
    (hA : A ⊆ s) (hR : R ⊆ s) (hd : Disjoint A R) : Layout (Fin (d+1)) P s m where
  block := Fin.cons A L.block
  assign := fun x => put A (x 0) (L.assign fun j => x j.succ)
  sub := by
    intro j
    cases j using Fin.cases with
    | zero => exact hA
    | succ j => exact (L.sub j).trans hR
  size := by
    intro j
    cases j using Fin.cases with
    | zero => exact ha
    | succ j => exact L.size j
  disjoint := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · exact hd.mono_right (L.sub _)
    · exact hd.symm.mono_left (L.sub _)
    · exact L.disjoint (mt (congrArg Fin.succ) h)
  fill := by
    intro x j i hi
    cases j using Fin.cases with
    | zero => exact if_pos hi
    | succ j =>
      have h : i ∉ A := disjoint_left.mp hd.symm (L.sub j hi)
      exact (if_neg h).trans (L.fill _ j i hi)
  blank := by
    intro x i h
    have hi : i ∉ A := h 0
    exact (if_neg hi).trans (L.blank _ i fun j => h j.succ)

end Layout
end PrimeLift

/- # Simultaneous elimination of unmarked and marked dependencies -/

namespace PrimeLift
open Finset

/-- After repeating variables on disjoint blocks, an unmarked function is
constant. Each function marked at a chosen letter depends on its block only.
Both conclusions hold for all assignments at once. -/
theorem compression (P U B : Type) [One P] [Finite P] [Finite U] [Finite B]
    (m d : ℕ) (C : Type) [Finite C] :
    ∃ n : ℕ, ∀ {I : Type} [DecidableEq I] (s : Finset I), n ≤ s.card →
      ∀ (f : (I → P) → C) (w : I → B → (I → P) → U),
      Erases m f → (∀ i b, Erases m (w i b)) →
      ∃ L : Layout (Fin d) P s m, ∀ x : Fin d → P,
        f (L.assign x) = f 1 ∧
        ∀ j i, i ∈ L.block j → ∀ b, w i b (L.assign x) = w i b (put (L.block j) (x j) 1) := by
  induction d generalizing C with
  | zero =>
    exact ⟨0, fun {_} _ s _ _ _ _ _ => ⟨Layout.empty _ _ _,fun _ => ⟨rfl,fun j => j.elim0⟩⟩⟩
  | succ d ih =>
    obtain ⟨r,hr⟩ := ih (P → C × (Fin m → B → U))
    obtain ⟨n,hn⟩ := reserve P C U B r m
    refine ⟨n+r,?_⟩
    intro I _ s hs f w hf hw
    obtain ⟨R,hR,he⟩ := exists_subset_card_eq (show r ≤ s.card by omega)
    obtain ⟨A,hA,ha,h⟩ := hn (s \ R) R (by rw [card_sdiff_of_subset hR]; omega) he f w hf hw
    have hd : Disjoint A R := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hA hi)).2
    let a : Fin m ≃ A := (Fintype.equivFinOfCardEq (by simpa using ha : Fintype.card A = m)).symm
    let g (v : I → P) (x : P) := (f (put A x v),fun j b => w (a j) b (put A x v))
    have hg : Erases m g := by
      apply Erases.pi
      intro x
      apply Erases.pair (hf.put _ _)
      apply Erases.pi
      intro j
      exact Erases.pi fun b => (hw _ b).put _ _
    obtain ⟨L,hL⟩ := hr R he.ge g w hg hw
    let M := L.prepend ha (hA.trans sdiff_subset) hR hd
    refine ⟨M,?_⟩
    intro x
    let z (j : Fin d) := x j.succ
    have hv := L.support z
    have e : M.assign x = put A (x 0) (L.assign z) := rfl
    have hh := h (x 0) _ hv
    have eq := congrFun (hL z).1 (x 0)
    constructor
    · rw [e]
      exact (congrArg Prod.fst eq).trans
        (h (x 0) 1 (fun _ _ => rfl)).1
    · intro j i hi b
      rw [e]
      cases j using Fin.cases with
      | zero =>
        obtain ⟨k,hk⟩ := a.surjective ⟨i,hi⟩
        have ht : (a k).val = i := congrArg Subtype.val hk
        rw [← ht]
        exact congrFun (congrFun (congrArg Prod.snd eq) k) b
      | succ j =>
        exact (hh.2 i (L.sub j hi) b).trans ((hL z).2 j i hi b)

end PrimeLift

/- # Evaluation, lifting and substitution of words -/

namespace PrimeLift
variable {P Q I J : Type} [Group P] [Group Q]

def letter (P : Type) [Group P] {I : Type} (i : I) : words P I :=
  ⟨fun x => x i,Subgroup.subset_closure ⟨i,rfl⟩⟩

def value (x : I → P) : words P I →* P :=
  (Pi.evalMonoidHom (fun _ : I → P => P) x).comp (words P I).subtype

@[simp] theorem value_apply (x : I → P) (w : words P I) : value x w = w.val x := rfl

@[simp] theorem value_letter (x : I → P) (i) : value x (letter P i) = x i := rfl

theorem value_trivial (w : words P I) : w.val 1 = 1 := by
  obtain ⟨w,hw⟩ := w
  dsimp only
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨_,rfl⟩ := hx; rfl
  | one => rfl
  | mul _ _ _ _ a b => exact (congrArg₂ (· * ·) a b).trans (one_mul _)
  | inv _ _ a => exact (congrArg Inv.inv a).trans inv_one

theorem lift_word (π : P →* Q) (w : words Q I) :
    ∃ v : words P I, ∀ x, π (v.val x) = w.val (π ∘ x) := by
  obtain ⟨w,hw⟩ := w
  dsimp only
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact ⟨letter P i,fun _ => rfl⟩
  | one => exact ⟨1,fun _ => map_one π⟩
  | mul _ _ _ _ a b =>
    obtain ⟨g,hg⟩ := a
    obtain ⟨h,hh⟩ := b
    exact ⟨g*h,fun x => (map_mul π (g.val x) (h.val x)).trans (congrArg₂ (· * ·) (hg x) (hh x))⟩
  | inv _ _ a =>
    obtain ⟨g,hg⟩ := a
    exact ⟨g⁻¹,fun x => (map_inv π (g.val x)).trans (congrArg Inv.inv (hg x))⟩

namespace Layout
variable {s : Finset I} {m : ℕ} (L : Layout J P s m)

theorem letter_mem (i : I) : (fun x => L.assign x i) ∈ words P J := by
  by_cases h : ∃ j, i ∈ L.block j
  · obtain ⟨j,hj⟩ := h
    rw [show (fun x => L.assign x i) = (letter P j).val from funext fun x => L.fill x j i hj]
    exact (letter P j).property
  · rw [show (fun x => L.assign x i) = 1 from funext fun x => L.blank x i (not_exists.mp h)]
    exact (words P J).one_mem

theorem comp_mem (w : words P I) : (fun x => w.val (L.assign x)) ∈ words P J := by
  obtain ⟨w,hw⟩ := w
  dsimp only
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact L.letter_mem i
  | one => exact (words P J).one_mem
  | mul _ _ _ _ a b => exact (words P J).mul_mem a b
  | inv _ _ a => exact (words P J).inv_mem a

def compress : words P I →* words P J :=
  MonoidHom.mk' (fun w : words P I => ⟨_, L.comp_mem w⟩) (fun _ _ => rfl)

@[simp] theorem compress_apply (w : words P I) (x) :
    (L.compress w).val x = w.val (L.assign x) := rfl

theorem compress_letter (j : J) (i : I) (h : i ∈ L.block j) :
    L.compress (letter P i) = letter P j :=
  Subtype.ext (funext fun x => L.fill x j i h)

theorem compress_out (i : I) (h : ∀ j, i ∉ L.block j) :
    L.compress (letter P i) = 1 := Subtype.ext (funext fun x => L.blank x i h)

end Layout
theorem single_letter [DecidableEq I] (w : words P I) (s : Finset I) :
    ∃ n : ℤ, ∀ a : P, w.val (put s a 1) = a ^ n := by
  obtain ⟨w,hw⟩ := w
  dsimp only
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    by_cases h : i ∈ s
    · exact ⟨1,fun a => by simp [put,h]⟩
    · exact ⟨0,fun a => by simp [put,h]⟩
  | one => exact ⟨0,fun a => (zpow_zero a).symm⟩
  | mul _ _ _ _ a b =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    exact ⟨i+j,fun x => by rw [Pi.mul_apply,hi,hj,zpow_add]⟩
  | inv _ _ a =>
    obtain ⟨i,hi⟩ := a
    exact ⟨-i,fun x => by rw [Pi.inv_apply,hi,zpow_neg]⟩

theorem Layout.cyclic [DecidableEq I] {s : Finset I} {m : ℕ} (L : Layout J P s m)
    (w : words P I) (j : J)
    (h : ∀ x, w.val (L.assign x) = w.val (put (L.block j) (x j) 1)) :
    L.compress w ∈ Subgroup.zpowers (letter P j) := by
  obtain ⟨n,hn⟩ := single_letter w (L.block j)
  exact Subgroup.mem_zpowers_iff.mpr ⟨n,Subtype.ext (funext fun x =>
    (map_zpow (value x) (letter P j) n).trans ((h x).trans (hn (x j))).symm)⟩

end PrimeLift

/- # Scalar lifting defects modulo locally constant coboundaries -/

namespace PrimeLift

variable {Γ P I X : Type} [Group Γ] [TopologicalSpace Γ] [Group P] {p : ℕ}

theorem locally_constant_pi {T : Type} [TopologicalSpace T] [Finite I]
    {f : T → I → X} (hf : ∀ i, IsLocallyConstant fun t => f t i) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  exact (Filter.eventually_all.mpr (fun i => (hf i).eventually_eq t)).mono fun _ h => funext h

def boundaries (p : ℕ) (Γ : Type) [Group Γ] [TopologicalSpace Γ] :
    AddSubgroup (Γ × Γ → ZMod p) where
  carrier := {c | ∃ u : Γ → ZMod p, IsLocallyConstant u ∧
    ∀ a b, c (a,b) = u a + u b - u (a*b)}
  zero_mem' := ⟨fun _ => 0,IsLocallyConstant.const _,fun _ _ => by simp⟩
  add_mem' := by
    rintro c d ⟨u,hu,h⟩ ⟨v,hv,k⟩
    refine ⟨fun a => u a + v a,hu.comp₂ hv (· + ·),?_⟩
    intro a b
    rw [Pi.add_apply,h,k]
    dsimp only; ring
  neg_mem' := by
    rintro c ⟨u,hu,h⟩
    refine ⟨fun a => -u a,hu.comp Neg.neg,?_⟩
    intro a b
    rw [Pi.neg_apply,h]
    dsimp only; ring

abbrev Defect (p : ℕ) (Γ : Type) [Group Γ] [TopologicalSpace Γ] :=
  (Γ × Γ → ZMod p) ⧸ boundaries p Γ

theorem killed (x : Defect p Γ) : p • x = 0 := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective x
  change p • QuotientAddGroup.mk' (boundaries p Γ) f = _
  rw [← map_nsmul]
  have hf : p • f = 0 := by ext; simp [nsmul_eq_mul]
  rw [hf,map_zero]

def err (f : Γ → P) (a b : Γ) : P := f a * f b * (f (a*b))⁻¹

def obstruction (z : P → ZMod p) (f : Γ → P) : Defect p Γ :=
  QuotientAddGroup.mk' (boundaries p Γ) fun ab => z (err f ab.1 ab.2)

theorem obstruction_zero (z : P → ZMod p) (f : Γ → P) :
    obstruction z f = 0 ↔ ∃ u : Γ → ZMod p, IsLocallyConstant u ∧
      ∀ a b, z (err f a b) = u a + u b - u (a*b) :=
  QuotientAddGroup.eq_zero_iff _

theorem obstruction_trivial {z : P → ZMod p} (hz : z 1 = 0) :
    obstruction z (fun _ : Γ => 1) = 0 := by
  apply (obstruction_zero _ _).mpr
  exact ⟨_,IsLocallyConstant.const 0, fun a b => by simp [err,hz,Function.const]⟩

omit [TopologicalSpace Γ] in
theorem err_value (f : Γ → words P I) (x : I → P) (a b : Γ) :
    err (fun g => (f g).val x) a b = (err f a b).val x := rfl

theorem obstruction_erases [DecidableEq I] {k n : ℕ} [hp : Fact p.Prime]
    (h : ∀ {J : Type} [DecidableEq J] (x y : J → P) (w : words P J)
      (f : P → ZMod p), Low k (fun s : Finset J => f (w.val (toggle x y s))))
    (hk : k < p^n) (z : P → ZMod p) (f : Γ → words P I) :
    Erases (p^n) (fun x => obstruction z (fun g => (f g).val x)) := by
  apply Erases.of_difference hp.out killed
  intro x y s hs
  let φ := QuotientAddGroup.mk' (boundaries p Γ)
  let c (t : Finset I) (ab : Γ × Γ) := z ((err f ab.1 ab.2).val (toggle x y t))
  change diff (fun t => φ (c t)) s = 0
  have he : diff c s = 0 := by
    ext ab
    rw [diff_apply]
    exact (h x y (err f ab.1 ab.2) z).diff_eq_zero (hs.symm ▸ hk)
  have e : φ (diff c s) = 0 := by rw [he,map_zero]
  simpa only [diff,map_sum,map_zsmul] using e

end PrimeLift

/- # A coordinate on a central kernel of prime order -/

namespace PrimeLift

/-- z identifies the kernel with a subgroup of the additive prime field.
Outside the kernel its values are immaterial. -/
structure Layer (p : ℕ) (P Q : Type) [Group P] [Group Q] where
  π : P →* Q
  onto : Function.Surjective π
  z : P → ZMod p
  zero : z 1 = 0
  add : ∀ a b, π a = 1 → π b = 1 → z (a*b) = z a + z b
  inj : ∀ a b, π a = 1 → π b = 1 → z a = z b → a = b
  central : ∀ a b, π a = 1 → a * b = b * a

namespace Layer
variable {p : ℕ} {P Q J : Type} [Group P] [Group Q] (D : Layer p P Q)

def kernel (J : Type) : Subgroup (words P J) where
  carrier := {w | ∀ x, D.π (w.val x) = 1}
  one_mem' := fun _ => map_one D.π
  mul_mem' := by
    intro a b ha hb x
    exact (map_mul D.π (a.val x) (b.val x)).trans
      ((congrArg₂ (· * ·) (ha x) (hb x)).trans (one_mul _))
  inv_mem' := by
    intro a ha x
    exact (map_inv D.π (a.val x)).trans ((congrArg Inv.inv (ha x)).trans inv_one)

theorem commute {w : words P J} (h : w ∈ D.kernel J) (u : words P J) :
    w * u = u * w :=
  Subtype.ext (funext fun x => D.central _ _ (h x))

theorem exponent {w : words P J} (h : w ∈ D.kernel J) : w ^ p = 1 := by
  have e (a : P) (ha : D.π a = 1) (n : ℕ) : D.z (a^n) = n • D.z a := by
    induction n with
    | zero => simp [D.zero]
    | succ n ih =>
      rw [pow_succ,D.add _ _ (by rw [map_pow,ha,one_pow]) ha,ih,add_nsmul,one_smul]
  apply Subtype.ext
  funext x
  change value x (w ^ p) = 1
  rw [map_pow,value_apply]
  exact D.inj _ _ (by rw [map_pow,h x,one_pow]) (map_one _) (by
    rw [e _ (h x),D.zero]
    simp [nsmul_eq_mul])

def code (w : words P J) : (J → P) → ZMod p := fun x => D.z (w.val x)

theorem code_inj {u v : words P J} (hu : u ∈ D.kernel J) (hv : v ∈ D.kernel J)
    (e : D.code u = D.code v) : u = v :=
  Subtype.ext (funext fun x => D.inj _ _ (hu x) (hv x) (congrFun e x))

theorem code_mul {u v : words P J} (hu : u ∈ D.kernel J) (hv : v ∈ D.kernel J) :
    D.code (u*v) = D.code u + D.code v :=
  funext fun x => D.add _ _ (hu x) (hv x)

theorem code_pow {w : words P J} (h : w ∈ D.kernel J) (n : ℕ) :
    D.code (w^n) = n • D.code w := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    exact funext fun _ => D.zero
  | succ n ih =>
    rw [pow_succ,D.code_mul ((D.kernel J).pow_mem h _) h,ih,add_nsmul,one_smul]

variable [Fact p.Prime]

def subspace (J : Type) : Submodule (ZMod p) ((J → P) → ZMod p) where
  carrier := {v | ∃ w ∈ D.kernel J, D.code w = v}
  zero_mem' := ⟨1,(D.kernel J).one_mem,funext fun _ => D.zero⟩
  add_mem' := by
    rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_, (D.kernel J).mul_mem hu hv,D.code_mul hu hv⟩
  smul_mem' := by
    rintro c a ⟨u,hu,rfl⟩
    exact ⟨u ^ c.val, (D.kernel J).pow_mem hu _, by
      rw [D.code_pow hu, ← Nat.cast_smul_eq_nsmul (R := ZMod p), ZMod.natCast_zmod_val]⟩

/-- A simultaneous additive retraction from arbitrary tables to tables
which are themselves words in the kernel. -/
theorem retract (J : Type) :
    ∃ g : ((J → P) → ZMod p) → words P J, (∀ x, g x ∈ D.kernel J) ∧
      (∀ x y, g (x+y) = g x * g y) ∧ ∀ w ∈ D.kernel J, g (D.code w) = w := by
  let S := D.subspace J
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let r := S.projectionOnto T hT
  choose g hg he using fun x => (show ∃ w ∈ D.kernel J, D.code w = (r x).val from (r x).property)
  refine ⟨g,hg,?_,?_⟩
  · intro x y
    apply D.code_inj (hg _) ((D.kernel J).mul_mem (hg _) (hg _))
    rw [D.code_mul (hg _) (hg _),he,he,he,map_add]
    rfl
  · intro w hw
    apply D.code_inj (hg _) hw
    rw [he]
    let b : S := ⟨_,w,hw,rfl⟩
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hT b)

end Layer
end PrimeLift

/- # One lift solving the scalar embedding problems simultaneously -/

namespace PrimeLift
namespace Layer
variable {p : ℕ} [Fact p.Prime] {Γ P Q J : Type} [Group Γ] [TopologicalSpace Γ]
    [Group P] [Group Q] (D : Layer p P Q)

omit [Fact p.Prime] in
theorem corrected_product {x y z a b c : words P J}
    (hb : b ∈ D.kernel J) (h : x * y * z⁻¹ * c = a * b) :
    c⁻¹ * z = a⁻¹ * x * (b⁻¹ * y) := by
  symm
  calc
    _ = b⁻¹ * (a⁻¹ * x) * y := by
      rw [← mul_assoc, D.commute ((D.kernel J).inv_mem hb) (a⁻¹ * x)]
    _ = (a*b)⁻¹ * (x*y) := by group
    _ = c⁻¹ * z := by rw [← h]; group

theorem correct [Finite P] [Finite J] (f : Γ → words P J) (hf : IsLocallyConstant f)
    (herr : ∀ a b, err f a b ∈ D.kernel J)
    (hz : ∀ x : J → P, obstruction D.z (fun a => (f a).val x) = 0) :
    ∃ F : Γ →* words P J, IsLocallyConstant F ∧
      ∀ a x, D.π ((F a).val x) = D.π ((f a).val x) := by
  choose u hu he using fun x => (obstruction_zero _ _).mp (hz x)
  let t (a : Γ) (x : J → P) := u x a
  have ht : IsLocallyConstant t := locally_constant_pi hu
  obtain ⟨g,hg,ha,hr⟩ := D.retract J
  let c (a : Γ) := g (t a)
  have hh (a b : Γ) : err f a b * c (a*b) = c a * c b := by
    have h : D.code (err f a b) + t (a*b) = t a + t b := by
      funext x
      exact eq_sub_iff_add_eq.mp (he x a b)
    have e := congrArg g h
    rw [ha,hr _ (herr _ _),ha] at e
    exact e
  let F : Γ →* words P J :=
    MonoidHom.mk' (fun a => (c a)⁻¹ * f a) (fun a b => D.corrected_product (hg _) (hh a b))
  refine ⟨F, (ht.comp g).comp₂ hf (fun a b => a⁻¹ * b), fun a x => ?_⟩
  change D.π (((g (t a)).val x)⁻¹ * (f a).val x) = _
  rw [map_mul,map_inv,hg _ x,inv_one,one_mul]

end Layer
end PrimeLift

/- # Block substitutions for relations and for marked words -/

namespace PrimeLift
open Finset

variable {Γ P Q : Type} [Group Γ] [TopologicalSpace Γ] [Group P] [Group Q]
    {p : ℕ} [hp : Fact p.Prime]

/-- The block size for a fixed finite p-group does not depend on the
number of output generators, the marks per letter or the number of colors. -/
theorem erasure_size [Finite P] (hP : IsPGroup p P) :
    ∃ m : ℕ, 0 < m ∧
      (∀ {I : Type} [DecidableEq I] (w : words P I), Erases m w.val) ∧
      ∀ {I : Type} [DecidableEq I] (z : P → ZMod p) (f : Γ → words P I),
        Erases m (fun x => obstruction z (fun g => (f g).val x)) := by
  obtain ⟨k,hk⟩ := word_degree hP
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt k hp.out.one_lt
  exact ⟨p^n,pow_pos hp.out.pos _,fun {_} _ => words_erase hk hn,
    fun {_} _ => obstruction_erases hk hn⟩

theorem merge_marks [Finite P] {m : ℕ}
    (hm : ∀ {I : Type} [DecidableEq I] (w : words P I), Erases m w.val)
    (B : Type) [Finite B] (d : ℕ) :
    ∃ n : ℕ, ∀ w : Fin n → B → words P (Fin n),
      ∃ L : Layout (Fin d) P univ m, ∀ j i, i ∈ L.block j → ∀ b,
        L.compress (w i b) ∈ Subgroup.zpowers (letter P j) := by
  obtain ⟨n,hn⟩ := compression P P B m d Unit
  refine ⟨n,fun w => ?_⟩
  obtain ⟨L,hL⟩ := hn (univ : Finset (Fin n)) (by simp) (fun _ => ())
    (fun i b => (w i b).val) (fun _ _ _ _ _ => rfl) (fun i b => hm _)
  exact ⟨L,fun j i hi b => L.cyclic _ _ fun x => (hL x).2 j i hi b⟩

namespace Layer

variable (D : Layer p P Q)

theorem merge_defects [Finite P] {m : ℕ}
    (hm : ∀ {I : Type} [DecidableEq I] (f : Γ → words P I),
      Erases m (fun x => obstruction D.z (fun g => (f g).val x)))
    (S : Set (Defect p Γ)) (hS : S.Finite) (d : ℕ) :
    ∃ n : ℕ, ∀ f : Γ → words P (Fin n), IsLocallyConstant f →
      (∀ a b, err f a b ∈ D.kernel _) →
      (∀ x, obstruction D.z (fun g => (f g).val x) ∈ S) →
      ∃ (L : Layout (Fin d) P univ m) (F : Γ →* words P (Fin d)),
        IsLocallyConstant F ∧ ∀ a x, D.π ((F a).val x) = D.π ((f a).val (L.assign x)) := by
  let : Finite S := hS
  obtain ⟨n,hn⟩ := compression P Unit Empty m d S
  refine ⟨n,?_⟩
  intro f hf he hs
  let c (x : Fin n → P) : S := ⟨_,hs x⟩
  have hc : Erases m c := by
    intro x y s h hxy
    apply Subtype.ext
    exact hm f x y s h fun a ha b hb hab => congrArg Subtype.val (hxy a ha b hb hab)
  obtain ⟨L,hL⟩ := hn (univ : Finset (Fin n)) (by simp) c (fun _ _ _ => ())
    hc (fun _ b => b.elim)
  let r := L.compress
  have hr (a b : Γ) : err (r ∘ f) a b ∈ D.kernel (Fin d) := by
    have eq : err (r ∘ f) a b = r (err f a b) := by simp [err]
    rw [eq]
    exact fun x => he a b (L.assign x)
  have hz (x : Fin d → P) : obstruction D.z (fun a => (r (f a)).val x) = 0 := by
    have hh : (fun a => (f a).val 1) = (fun _ => 1) := funext fun a => value_trivial _
    exact (congrArg Subtype.val (hL x).1).trans
      ((congrArg (obstruction D.z) hh).trans (obstruction_trivial D.zero))
  obtain ⟨F,hF,h⟩ := D.correct _ (hf.comp r) hr hz
  exact ⟨L,F,hF,h⟩

end Layer
end PrimeLift

/- # Marking the inertia and Frobenius generators of a word map -/

namespace PrimeLift
open Finset

structure Places (Γ T : Type) where
  inertia : T → Γ
  frobenius : T → Γ

structure Marks (I B T : Type) where
  atPrime : I → B → T
  inj : ∀ i b j c, atPrime i b = atPrime j c → i = j ∧ b = c

namespace Marks

variable {I J P B T Γ : Type} {m : ℕ} {s : Finset I} [Group P]
    (M : Marks I B T) (L : Layout J P s m)

def selected (t : T) : Prop := ∃ i b, M.atPrime i b = t

theorem finite_selected [Finite I] [Finite B] : {t | M.selected t}.Finite := by
  exact (Set.finite_range (fun x : I × B => M.atPrime x.1 x.2)).subset
    fun _ ⟨i,b,h⟩ => ⟨(i,b),h⟩

noncomputable def labels (L : Layout J P s m) (j : J) : Fin m ≃ L.block j :=
  (Fintype.equivFinOfCardEq (by simp [L.size] : Fintype.card (L.block j) = m)).symm

noncomputable def merge : Marks J (Fin m × B) T where
  atPrime := fun j a => M.atPrime (labels L j a.1).val a.2
  inj := by
    rintro i ⟨u,b⟩ j ⟨v,c⟩ he
    obtain ⟨he,hbc⟩ := M.inj _ b _ c he
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (L.disjoint h) (labels L i u).property
        (he.symm ▸ (labels L j v).property)
    subst j
    exact ⟨rfl,Prod.ext ((labels L i).injective (Subtype.ext he)) hbc⟩

theorem inside (j : J) (i : I) (hi : i ∈ L.block j) (b : B) :
    (M.merge L).selected (M.atPrime i b) := by
  obtain ⟨u,hu⟩ := (labels L j).surjective ⟨i,hi⟩
  exact ⟨j,(u,b),congrArg (fun x : L.block j => M.atPrime x.val b) hu⟩

variable (A : Places Γ T)

def Aligned (f : Γ → words P I) : Prop :=
  (∀ i b, f (A.inertia (M.atPrime i b)) = letter P i) ∧
  ∀ t, ¬ M.selected t → f (A.inertia t) = 1

def Controlled (f : Γ → words P I) : Prop :=
  M.Aligned A f ∧
  ∀ i b, f (A.frobenius (M.atPrime i b)) ∈ Subgroup.zpowers (letter P i)

theorem align_merge {f : Γ → words P I} (hf : M.Aligned A f) :
    (M.merge L).Aligned A (L.compress ∘ f) := by
  constructor
  · rintro j ⟨u,b⟩
    change L.compress (f (A.inertia (M.atPrime (labels L j u).val b))) = _
    rw [hf.1, L.compress_letter j _ (labels L j u).property]
  · intro t ht
    by_cases h : M.selected t
    · obtain ⟨i,b,rfl⟩ := h
      rw [Function.comp_apply,hf.1]
      exact L.compress_out i (fun j hi => ht (M.inside L j i hi b))
    · rw [Function.comp_apply,hf.2 t h,map_one]

theorem control_merge {f : Γ → words P I} (hf : M.Aligned A f)
    (hw : ∀ j i, i ∈ L.block j → ∀ b,
      L.compress (f (A.frobenius (M.atPrime i b))) ∈ Subgroup.zpowers (letter P j)) :
    (M.merge L).Controlled A (L.compress ∘ f) := by
  refine ⟨M.align_merge L A hf,?_⟩
  rintro j ⟨u,b⟩
  exact hw j _ (labels L j u).property b

end Marks
end PrimeLift

/- # Prescribing finitely many images of inertia in an abelian group -/

namespace PrimeLift

variable {T Γ H : Type} [Group Γ] [TopologicalSpace Γ] [Group H] {m : ℕ}

def Isolated (A : Places Γ T) (m : ℕ) (t : T) : Prop :=
  ∃ χ : Γ → ZMod m, IsLocallyConstant χ ∧
    (∀ a b, χ (a*b) = χ a + χ b) ∧ χ (A.inertia t) = 1 ∧
    ∀ u, u ≠ t → χ (A.inertia u) = 0

theorem interpolate [NeZero m] (A : Places Γ T) (hc : IsMulCommutative H)
    (x : T → H) (hx : ∀ t, x t ^ m = 1) (hs : {t | x t ≠ 1}.Finite)
    (hχ : ∀ t, x t ≠ 1 → Isolated A m t) :
    ∃ f : Γ →* H, IsLocallyConstant f ∧ ∀ t, f (A.inertia t) = x t := by
  classical
  let : CommGroup H := { ‹Group H› with mul_comm := isMulCommutative_iff.mp hc }
  let S := hs.toFinset
  have mem (t : T) : t ∈ S ↔ x t ≠ 1 := hs.mem_toFinset
  choose χ hχ' hadd hone hoff using fun t : S => hχ t ((mem t).mp t.property)
  let v (g : Γ) (t : S) := x t ^ (χ t g).val
  let f : Γ →* H := MonoidHom.mk' (fun g : Γ => ∏ t : S, v g t) (by
    intro a b
    simp only [v,hadd,GaloisLift.valpow_add (hx _),Finset.prod_mul_distrib])
  have hv : IsLocallyConstant v :=
    locally_constant_pi (fun t => (hχ' t).comp (fun c => x t ^ c.val))
  refine ⟨f,hv.comp (fun w => ∏ t, w t),fun t => ?_⟩
  change ∏ i : S, v (A.inertia t) i = x t
  by_cases ht : x t = 1
  · rw [ht]
    apply Finset.prod_eq_one
    intro i _
    have hti : t ≠ i.val := fun e => (mem i.val).mp i.property (e ▸ ht)
    simp [v,hoff i t hti]
  · let a : S := ⟨t,(mem t).mpr ht⟩
    rw [Finset.prod_eq_single a]
    · change x a.val ^ (χ a (A.inertia a.val)).val = x a.val
      rw [hone,ZMod.val_one_eq_one_mod,GaloisLift.pow_mod_period (hx a.val),pow_one]
    · intro i _ hi
      have hti : t ≠ i.val := fun e => hi (Subtype.ext e.symm)
      simp [v,hoff i t hti]
    · simp

namespace Marks
variable {I B : Type} (M : Marks I B T)

noncomputable def prescription (P : Type) [Group P] (t : T) : words P I := by
  classical
  exact if h : M.selected t then letter P h.choose else 1

@[simp] theorem pres_at (P : Type) [Group P] (i : I) (b : B) :
    M.prescription P (M.atPrime i b) = letter P i := by
  have h : M.selected (M.atPrime i b) := ⟨i,b,rfl⟩
  rw [prescription,dif_pos h]
  obtain ⟨b',hb'⟩ := h.choose_spec
  exact congrArg (letter P) (M.inj _ b' i b hb').1

theorem pres_off (P : Type) [Group P] (t : T) (h : ¬ M.selected t) :
    M.prescription P t = 1 := by rw [prescription,dif_neg h]

omit [Group Γ] [TopologicalSpace Γ] in
theorem of_prescription (A : Places Γ T) {P : Type} [Group P] (f : Γ → words P I)
    (h : ∀ t, f (A.inertia t) = M.prescription P t) : M.Aligned A f :=
  ⟨fun i b => (h _).trans (M.pres_at _ i b),fun t ht => (h t).trans (M.pres_off _ t ht)⟩

end Marks
end PrimeLift

/- # Families of word realizations with boundedly many marks per generator -/

namespace PrimeLift

variable {T Γ P I B : Type} [Group Γ] [TopologicalSpace Γ] [Group P] {p : ℕ}

structure Tame (A : Places Γ T) (p : ℕ) : Prop where
  few : ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ f : Γ →* G, IsLocallyConstant f → {t | f (A.inertia t) ≠ 1}.Finite
  character : ∀ t, Isolated A p t
  many : ∀ k n : ℕ, ∃ i : Fin n → T, Function.Injective i ∧
    ∀ j, Isolated A (p^k) (i j)

def Prescribed (A : Places Γ T) (P B : Type) [Group P] : Prop :=
  ∀ n : ℕ, ∃ (M : Marks (Fin n) B T) (ρ : Γ →* words P (Fin n)),
    IsLocallyConstant ρ ∧ M.Aligned A ρ

def System (A : Places Γ T) (P : Type) [Group P] : Prop :=
  ∃ (B : Type) (_ : Finite B) (_ : Nonempty B), ∀ n : ℕ,
    ∃ (M : Marks (Fin n) B T) (ρ : Γ →* words P (Fin n)),
      IsLocallyConstant ρ ∧ M.Controlled A ρ

variable [Fact p.Prime]

theorem words_p_group [Finite P] (h : IsPGroup p P) (I : Type) : IsPGroup p (words P I) := by
  have hf : IsPGroup p ((I → P) → P) := by
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp h
    intro f
    refine ⟨k,?_⟩
    funext x
    rw [Pi.pow_apply, ← hk]
    exact pow_card_eq_one'
  exact hf.to_subgroup _

theorem Prescribed.upgrade {A : Places Γ T} [Finite P] [Finite B] [Nonempty B]
    (h : Prescribed A P B) (hP : IsPGroup p P) : System A P := by
  obtain ⟨m,hm,hme,_⟩ := erasure_size (Γ := Γ) hP
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨Fin m × B,inferInstance,inferInstance,fun d => ?_⟩
  obtain ⟨n,hn⟩ := merge_marks hme B d
  obtain ⟨M,ρ,hρ,ha⟩ := h n
  obtain ⟨L,hL⟩ := hn fun i b => ρ (A.frobenius (M.atPrime i b))
  exact ⟨M.merge L,L.compress.comp ρ,hρ.comp L.compress,M.control_merge L A ha hL⟩

theorem System.surjects {A : Places Γ T} [Finite P] (h : System A P) :
    ∃ ρ : Γ →* P, IsLocallyConstant ρ ∧ Function.Surjective ρ := by
  let : Fintype P := Fintype.ofFinite _
  obtain ⟨B,_,⟨b⟩,hs⟩ := h
  obtain ⟨M,f,hf,ha⟩ := hs (Fintype.card P)
  let x := (Fintype.equivFin P).symm
  refine ⟨(value x).comp f,hf.comp (value x),fun g => ?_⟩
  obtain ⟨i,rfl⟩ := x.surjective g
  exact ⟨A.inertia (M.atPrime i b),by rw [MonoidHom.comp_apply,ha.1.1,value_letter]⟩

theorem Tame.abelian {A : Places Γ T} (h : Tame A p)
    (C : Type) [CommGroup C] [Finite C] (hp : IsPGroup p C)
    (k : ℕ) (hk : ∀ x : C, x ^ (p^k) = 1) : System A C := by
  suffices hs : Prescribed A C Unit from hs.upgrade hp
  intro n
  obtain ⟨i,hi,he⟩ := h.many k n
  let M : Marks (Fin n) Unit T :=
    ⟨fun j _ => i j,fun _ _ _ _ h => ⟨hi h,Subsingleton.elim _ _⟩⟩
  have hfin : {t | M.prescription C t ≠ 1}.Finite :=
    M.finite_selected.subset fun t ht => by_contra fun hn => ht (M.pres_off C t hn)
  have hchar : ∀ t, M.prescription C t ≠ 1 → Isolated A (p^k) t := by
    intro t ht
    have hs : M.selected t := by_contra fun hn => ht (M.pres_off C t hn)
    obtain ⟨j,b,rfl⟩ := hs
    exact he j
  have hexp (t : T) : M.prescription C t ^ (p^k) = 1 := by
    apply Subtype.ext
    funext x
    exact (map_pow (value x) (M.prescription C t) _).trans (hk _)
  obtain ⟨f,hf,ha⟩ := interpolate A inferInstance _ hexp hfin hchar
  exact ⟨M,f,hf,M.of_prescription A _ ha⟩

end PrimeLift

/- # Correcting the tame inertia of a lifted word map -/

namespace PrimeLift

variable {T Γ P Q I B : Type} [Group Γ] [TopologicalSpace Γ] [Group P] [Group Q]
  [Finite P] [Finite I] [Finite B] {p : ℕ} [Fact p.Prime]

theorem Tame.align {A : Places Γ T} (h : Tame A p) (hP : IsPGroup p P)
    (M : Marks I B T) (D : Layer p P Q) (ρ : Γ →* words P I) (hρ : IsLocallyConstant ρ)
    (e : ∀ t x, D.π ((ρ (A.inertia t)).val x) = D.π ((M.prescription P t).val x)) :
    ∃ F : Γ →* words P I, IsLocallyConstant F ∧ M.Aligned A F := by
  let z (t : T) := M.prescription P t * (ρ (A.inertia t))⁻¹
  have hm (t : T) : z t ∈ D.kernel I := by
    intro x
    change D.π ((M.prescription P t).val x * ((ρ (A.inertia t)).val x)⁻¹) = 1
    rw [map_mul,map_inv,e,mul_inv_cancel]
  let v (t : T) : D.kernel I := ⟨z t,hm t⟩
  have hf : {t | v t ≠ 1}.Finite := by
    refine (M.finite_selected.union (h.few _ (words_p_group hP I) ρ hρ)).subset ?_
    intro t ht
    by_contra hn
    have hs : ¬ M.selected t := fun hh => hn (Or.inl hh)
    have he : ρ (A.inertia t) = 1 := by_contra fun hh => hn (Or.inr hh)
    exact ht (Subtype.ext (show z t = 1 by unfold z; rw [he,M.pres_off _ t hs,inv_one,one_mul]))
  have hc : IsMulCommutative (D.kernel I) :=
    isMulCommutative_iff.mpr fun x _ => Subtype.ext (D.commute x.property _)
  have hv (t : T) : v t ^ p = 1 := Subtype.ext (D.exponent (hm t))
  obtain ⟨u,hu,he⟩ := interpolate A hc v hv hf (fun t _ => h.character t)
  let F : Γ →* words P I := MonoidHom.mk' (fun g => (u g).val * ρ g) (by
    intro g a
    rw [map_mul,map_mul,Subgroup.coe_mul,mul_assoc,← mul_assoc (u a).val,
      D.commute (u a).property (ρ g),mul_assoc,mul_assoc])
  refine ⟨F,hu.comp₂ hρ (fun x y => x.val * y), M.of_prescription A _ ?_⟩
  intro t
  change (u (A.inertia t)).val * ρ (A.inertia t) = _
  rw [he]
  exact inv_mul_cancel_right _ _

end PrimeLift

/- # The finite arithmetic input to the p-group induction -/

namespace PrimeLift
open Finset

abbrev Cycle (m : ℕ) := Multiplicative (ZMod m)
def gen (m : ℕ) : Cycle m := Multiplicative.ofAdd 1

variable {T Γ P Q I B J : Type} [Group Γ] [TopologicalSpace Γ] [Group P] [Group Q]
  {p m r : ℕ} {A : Places Γ T}

def Admissible (A : Places Γ T) (u : Γ →* Q) (χ : Γ →* Cycle m) : Prop :=
  ∀ t, (u (A.inertia t) = 1 ∧ χ (A.inertia t) = 1) ∨
    (χ (A.inertia t) = gen m ∧ ∃ k : ℤ,
      u (A.frobenius t) = u (A.inertia t) ^ k ∧
      χ (A.frobenius t) = χ (A.inertia t) ^ k)

/-- The only cohomological input. The auxiliary cyclic character is needed
because a specialization of a word can lower the order of its inertia.
The element c lets us ask for triviality on complex conjugation. -/
def Bounded (A : Places Γ T) (D : Layer p P Q) (m : ℕ) : Prop :=
  ∃ (c : Γ) (S : Set (Defect p Γ)), S.Finite ∧
    ∀ (u : Γ →* Q) (χ : Γ →* Cycle m) (f : Γ → P),
      IsLocallyConstant u → IsLocallyConstant χ → IsLocallyConstant f →
      (∀ a, D.π (f a) = u a) → Admissible A u χ → u c = 1 → χ c = 1 → obstruction D.z f ∈ S

omit [TopologicalSpace Γ] in
theorem Marks.admissible (M : Marks I B T) {ρ : Γ →* words Q I}
    (h : M.Controlled A ρ) (x : I → Q)
    (e : Q →* Cycle m) (y : Q) (hy : e y = gen m) :
    Admissible A ((value x).comp ρ) (e.comp ((value (fun _ => y)).comp ρ)) := by
  intro t
  by_cases ht : M.selected t
  · obtain ⟨i,b,rfl⟩ := ht
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (h.2 i b)
    right
    simp only [MonoidHom.comp_apply, h.1.1, ← hk, map_zpow, value_letter, hy]
    exact ⟨trivial,k,rfl,rfl⟩
  · left
    simp only [MonoidHom.comp_apply,h.1.2 _ ht,map_one,and_self]

omit [Group Γ] [TopologicalSpace Γ] in
theorem Marks.pres_merge (M : Marks I B T) {s : Finset I} (L : Layout J P s r)
    {ρ : Γ → words Q I} (h : M.Aligned A ρ) (π : P →* Q) (t : T) (x : J → P) :
    (ρ (A.inertia t)).val (π ∘ L.assign x) =
      π (((M.merge L).prescription P t).val x) := by
  by_cases ht : (M.merge L).selected t
  · obtain ⟨j,⟨a,b⟩,rfl⟩ := ht
    rw [Marks.pres_at]
    change (ρ (A.inertia (M.atPrime (labels L j a).val b))).val _ = π (x j)
    rw [h.1]
    exact congrArg π (L.fill x j _ (labels L j a).property)
  · rw [Marks.pres_off _ _ _ ht]
    by_cases hu : M.selected t
    · obtain ⟨i,b,rfl⟩ := hu
      rw [h.1]
      exact congrArg π (L.blank x i fun j hj => ht (M.inside L j i hj b))
    · rw [h.2 t hu]
      exact (map_one π).symm

variable [Fact p.Prime]

/-- A simultaneous merge can also kill the word at a prescribed element. -/
theorem System.clean [Finite Q] (h : System A Q) (hQ : IsPGroup p Q) (c : Γ) :
    ∃ (B : Type) (_ : Finite B) (_ : Nonempty B), ∀ n : ℕ,
      ∃ (M : Marks (Fin n) B T) (ρ : Γ →* words Q (Fin n)),
        IsLocallyConstant ρ ∧ M.Controlled A ρ ∧ ρ c = 1 := by
  obtain ⟨B,_,_,hb⟩ := h
  obtain ⟨s,hs,he,_⟩ := erasure_size (Γ := Γ) hQ
  let : NeZero s := ⟨hs.ne'⟩
  refine ⟨Fin s × B,inferInstance,inferInstance,fun d => ?_⟩
  obtain ⟨n,hn⟩ := compression Q Q B s d Q
  obtain ⟨M,ρ,hρ,ha⟩ := hb n
  let w (i : Fin n) (b : B) := ρ (A.frobenius (M.atPrime i b))
  obtain ⟨L,hL⟩ := hn (univ : Finset (Fin n)) (by simp) (ρ c).val (fun i b => (w i b).val)
    (he _) (fun _ _ => he _)
  refine ⟨M.merge L,L.compress.comp ρ,hρ.comp L.compress,M.control_merge L A ha.1 ?_,?_⟩
  · exact fun j i hi b => L.cyclic _ _ fun x => (hL x).2 j i hi b
  · exact Subtype.ext (funext fun x => (hL x).1.trans (value_trivial _))

theorem System.lift [Finite P] (h : System A Q) (D : Layer p P Q)
    (hP : IsPGroup p P) (ht : Tame A p) (hb : Bounded A D m)
    (e : Q →* Cycle m) (y : Q) (hy : e y = gen m) : System A P := by
  let : Finite Q := Finite.of_surjective D.π D.onto
  obtain ⟨c,S,hS,hh⟩ := hb
  obtain ⟨B,_,_,hB⟩ := h.clean (hP.of_surjective D.π D.onto) c
  obtain ⟨r,hr,_,hc⟩ := erasure_size (Γ := Γ) hP
  let : NeZero r := ⟨hr.ne'⟩
  suffices hs : Prescribed A P (Fin r × B) from hs.upgrade hP
  intro d
  obtain ⟨n,hn⟩ := D.merge_defects (fun {_} _ => hc D.z) S hS d
  obtain ⟨M,ρ,hρ,ha,hc0⟩ := hB n
  choose v hv using fun w : words Q (Fin n) => lift_word D.π w
  let f := v ∘ ρ
  have hf : IsLocallyConstant f := hρ.comp v
  have he (a b : Γ) : err f a b ∈ D.kernel (Fin n) := by
    intro x
    change D.π ((v (ρ a)).val x * (v (ρ b)).val x * ((v (ρ (a*b))).val x)⁻¹) = 1
    rw [map_mul,map_mul,map_inv,hv,hv,hv,map_mul]
    exact mul_inv_cancel _
  have hs (x : Fin n → P) : obstruction D.z (fun a => (f a).val x) ∈ S := by
    refine hh ((value (D.π ∘ x)).comp ρ) (e.comp ((value (fun _ => y)).comp ρ)) _ (hρ.comp (value (D.π ∘ x)))
      ((hρ.comp (value (fun _ => y))).comp e) (hf.comp (value x))
      (fun a => hv (ρ a) x) (M.admissible ha _ e y hy) (by simp only [MonoidHom.comp_apply,hc0,map_one])
      (by simp only [MonoidHom.comp_apply,hc0,map_one])
  obtain ⟨L,F,hF,h⟩ := hn f hf he hs
  obtain ⟨G,hG,hg⟩ := ht.align hP (M.merge L) D F hF
    (fun t x => (h _ x).trans ((hv _ _).trans (M.pres_merge L ha.1 D.π t x)))
  exact ⟨M.merge L,G,hG,hg⟩

end PrimeLift

/- # A central quotient of prime order with an auxiliary cyclic coordinate -/

namespace PrimeLift

variable {P Q : Type} [Group P] [Group Q] {p m : ℕ} [hp : Fact p.Prime]

theorem cycle_card (m : ℕ) : Nat.card (Cycle m) = m := Nat.card_zmod m

theorem central_prime [Finite P] [Nontrivial P] (hP : IsPGroup p P) :
    ∃ Z : Subgroup P, Z ≤ Subgroup.center P ∧ Nat.card Z = p := by
  have hc := hP.center_nontrivial
  obtain ⟨k,hk,he⟩ := (hP.to_subgroup _).nontrivial_iff_card.mp hc
  let : Fintype (Subgroup.center P) := Fintype.ofFinite _
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card (G := Subgroup.center P) p
    (by rw [← Nat.card_eq_fintype_card,he]; exact dvd_pow_self p hk.ne')
  refine ⟨Subgroup.zpowers a.val,Subgroup.zpowers_le.mpr a.property,?_⟩
  simpa only [Nat.card_zpowers,Subgroup.orderOf_coe] using ha

theorem normal_central {Z : Subgroup P} (hZ : Z ≤ Subgroup.center P) : Z.Normal := by
  exact ⟨fun a ha b => by rw [Subgroup.mem_center_iff.mp (hZ ha) b,mul_inv_cancel_right]; exact ha⟩

theorem smaller [Finite P] (Z : Subgroup P) [Z.Normal] (hz : Nat.card Z = p) :
    Nat.card (P ⧸ Z) < Nat.card P := by
  have eq := Z.card_eq_card_quotient_mul_card_subgroup
  rw [hz] at eq
  rw [eq]
  exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt

set_option maxHeartbeats 600000 in
theorem layer_product (m : ℕ) (Z : Subgroup P) [Z.Normal]
    (hZ : Z ≤ Subgroup.center P) (hz : Nat.card Z = p) :
    Nonempty (Layer p (P × Cycle m) ((P ⧸ Z) × Cycle m)) := by
  classical
  let e : Z ≃* Cycle p := mulEquivOfPrimeCardEq hz (cycle_card p)
  let π := (QuotientGroup.mk' Z).prodMap (MonoidHom.id (Cycle m))
  let z (a : P × Cycle m) : ZMod p :=
    if h : a.1 ∈ Z then (e ⟨a.1,h⟩).toAdd else 0
  have ker (a : P × Cycle m) (ha : π a = 1) : a.1 ∈ Z ∧ a.2 = 1 :=
    ⟨(QuotientGroup.eq_one_iff _).mp (congrArg Prod.fst ha),congrArg Prod.snd ha⟩
  refine ⟨⟨π,?_,z,?_,?_,?_,?_⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨c,hc⟩ := QuotientGroup.mk'_surjective Z a
    exact ⟨(c,b),Prod.ext hc rfl⟩
  · have he : e 1 = 1 := map_one _
    exact (dif_pos (show (1 : P) ∈ Z from Z.one_mem)).trans (congrArg Multiplicative.toAdd he)
  · intro a b ha hb
    obtain ⟨hx,_⟩ := ker a ha
    obtain ⟨hy,_⟩ := ker b hb
    unfold z
    rw [Prod.fst_mul,dif_pos hx,dif_pos hy,dif_pos (Z.mul_mem hx hy)]
    change (e ((⟨a.1,hx⟩ : Z) * ⟨b.1,hy⟩)).toAdd = _
    rw [map_mul]; rfl
  · intro a b ha hb h
    obtain ⟨hx,hu⟩ := ker a ha
    obtain ⟨hy,hv⟩ := ker b hb
    unfold z at h
    rw [dif_pos hx,dif_pos hy] at h
    exact Prod.ext (congrArg Subtype.val (e.injective (Multiplicative.toAdd.injective h)))
      (hu.trans hv.symm)
  · intro a b ha
    exact Prod.ext (Subgroup.mem_center_iff.mp (hZ (ker a ha).1) b.1).symm (mul_comm a.2 b.2)

end PrimeLift

/- # A criterion for all finite p-groups from isolated characters and bounded defects -/

namespace PrimeLift

variable {Γ T : Type} [Group Γ] [TopologicalSpace Γ] {A : Places Γ T}
    {p : ℕ} [hp : Fact p.Prime]

def FiniteDefects (A : Places Γ T) (p : ℕ) : Prop :=
  ∀ (P Q : Type) [Group P] [Group Q] [Finite P] [Finite Q],
    IsPGroup p P → IsPGroup p Q → ∀ k : ℕ, (∀ x : P, x ^ (p^k) = 1) →
      ∀ D : Layer p P Q, Bounded A D (p^k)

theorem times_cycle (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) (k : ℕ) :
    IsPGroup p (P × Cycle (p^k)) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hP
  exact IsPGroup.of_card (n := n+k) (by rw [Nat.card_prod,hn,cycle_card,pow_add])

omit hp in
theorem times_exponent (P : Type) [Group P] (k : ℕ) (h : ∀ x : P, x ^ (p^k) = 1)
    (x : P × Cycle (p^k)) : x ^ (p^k) = 1 := by
  have he : x.2 ^ (p^k) = 1 := by
    have he : x.2 ^ Nat.card (Cycle (p^k)) = 1 := pow_card_eq_one'
    rwa [cycle_card] at he
  exact Prod.ext (h x.1) he

theorem Tame.build (h : Tame A p) (hb : FiniteDefects A p) (k : ℕ)
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P)
    (he : ∀ x : P, x ^ (p^k) = 1) : System A (P × Cycle (p^k)) := by
  have ht := times_cycle P hP k
  have hx := times_exponent P k he
  cases subsingleton_or_nontrivial P with
  | inl h0 =>
    let : CommGroup P := { ‹Group P› with mul_comm := fun x y => Subsingleton.elim _ _ }
    exact h.abelian _ ht k hx
  | inr h0 =>
    obtain ⟨Z,hZ,hz⟩ := central_prime hP
    let : Z.Normal := normal_central hZ
    have hq := hP.to_quotient Z
    have heq (x : P ⧸ Z) : x ^ (p^k) = 1 := by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective Z x
      rw [← map_pow,he,map_one]
    have H := h.build hb k _ hq heq
    obtain ⟨D⟩ := layer_product (p^k) Z hZ hz
    exact H.lift D ht h (hb _ _ ht (times_cycle _ hq k) k hx D)
      (MonoidHom.snd _ _) (1,gen _) rfl
termination_by Nat.card P
decreasing_by exact smaller Z hz

theorem Tame.solve_p_groups (h : Tame A p) (hb : FiniteDefects A p)
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) :
    ∃ ρ : Γ →* P, IsLocallyConstant ρ ∧ Function.Surjective ρ := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hP
  have he (x : P) : x ^ (p^k) = 1 := by rw [← hk]; exact pow_card_eq_one'
  obtain ⟨ρ,hρ,ho⟩ := (h.build hb k P hP he).surjects
  refine ⟨(MonoidHom.fst _ _).comp ρ,hρ.comp Prod.fst,fun a => ?_⟩
  obtain ⟨b,hb⟩ := ho (a,1)
  exact ⟨b,congrArg Prod.fst hb⟩

end PrimeLift

/- # From an absolute Galois epimorphism to the conjecture's realization type -/

namespace InverseGalois
open IntermediateField
universe u v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/InverseGalois.inverse_galois_problem.variants.complex_rational_functions.R1.lean#L1695-L1709 (via LTS Wiki)
theorem realizable_of_closed_quotient {K L : Type u} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {G : Type v} [Group G]
    (f : (L ≃ₐ[K] L) →* G) (onto : Function.Surjective f)
    (closed : IsClosed (f.ker : Set (L ≃ₐ[K] L))) :
    IsRealizable K G := by
  let H : ClosedSubgroup (L ≃ₐ[K] L) := ⟨f.ker, closed⟩
  let : H.toSubgroup.Normal := f.normal_ker
  exact ⟨⟨{
    L := fixedField H.toSubgroup
    to_field := inferInstance
    to_algebra := inferInstance
    to_isGalois := inferInstance
    iso := (QuotientGroup.quotientKerEquivOfSurjective f onto).symm.trans
      (InfiniteGalois.normalAutEquivQuotient H)
  }⟩⟩

end InverseGalois

namespace PrimeLift
open InverseGalois

abbrev Omega := AlgebraicClosure ℚ
abbrev Absolute := Gal(Omega/ℚ)

instance absolute_galois : IsGalois ℚ Omega := by
  have h (K : Type) [Field K] [CharZero K] : IsGalois K (AlgebraicClosure K) := inferInstance
  have a := h ℚ
  have e : (AlgebraicClosure.instAlgebra (R := ℚ) (k := ℚ)) = (inferInstance : Algebra ℚ Omega) :=
    Subsingleton.elim _ _
  rw [e] at a
  exact a

theorem by_quotient {G : Type*} [Group G] (ρ : Absolute →* G)
    (hρ : IsLocallyConstant ρ) (ho : Function.Surjective ρ) : IsRealizable ℚ G :=
  realizable_of_closed_quotient ρ ho (hρ.isClosed_fiber 1)

theorem conditional {T : Type} {A : Places Absolute T} {p : ℕ} [Fact p.Prime]
    (h : Tame A p) (hb : FiniteDefects A p) (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup p P) : IsRealizable ℚ P := by
  obtain ⟨S, _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} P
  obtain ⟨ρ,hρ,ho⟩ := h.solve_p_groups hb S (hP.of_equiv e)
  exact by_quotient (e.symm.toMonoidHom.comp ρ) (hρ.comp e.symm) (e.symm.surjective.comp ho)

end PrimeLift

/- # Geometric points above finite values of a parameter -/

namespace RegularProducts
open Polynomial
variable {A B K Ω : Type} [CommRing A] [CommRing B] [Field K] [Field Ω] [IsAlgClosed Ω]

theorem point_lift [IsDomain A] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] [Algebra A Ω] [FaithfulSMul A Ω] : Nonempty (B →ₐ[A] Ω) :=
  ⟨IsAlgClosed.lift⟩

theorem extend_point [IsDomain A] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] (e : A →+* Ω) :
    ∃ F : B →+* Ω, ∀ a, F (algebraMap A B a) = e a := by
  let P := RingHom.ker e
  let : P.IsPrime := RingHom.ker_isPrime e
  have hP : RingHom.ker (algebraMap A B) ≤ P := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)]
    exact bot_le
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P hP
  let : Q.LiesOver P := (Ideal.liesOver_iff _ _).mpr hl.symm
  let : Algebra (A ⧸ P) Ω := e.kerLift.toAlgebra
  let : FaithfulSMul (A ⧸ P) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective e)
  obtain ⟨f⟩ := point_lift (A := A ⧸ P) (B := B ⧸ Q) (Ω := Ω)
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  exact f.commutes (Ideal.Quotient.mk P a)

end RegularProducts

/- # Transitivity on geometric points for a compact group with discrete orbits -/

namespace PrimeLift
open Polynomial MulAction

variable {G B k : Type} [Group G] [CommRing B] [CommRing k] [MulSemiringAction G B]

theorem agreement_map (u v : B →+* k) (h : ∀ b : B, (∀ g : G, g • b = b) → u b = v b)
    (f : B[X]) (hf : ∀ g : G, g • f = f) : f.map u = f.map v := by
  ext i
  rw [coeff_map, coeff_map]
  exact h _ fun g => by rw [← coeff_smul, hf]

variable [TopologicalSpace G] [CompactSpace G] [IsDomain k]

theorem agreement_orbit (u v : B →+* k) (h : ∀ b : B, (∀ g : G, g • b = b) → u b = v b)
    (b : B) (hc : IsLocallyConstant fun g : G => g • b) :
    ∃ g : G, u (g • b) = v b := by
  classical
  let : Fintype (orbit G b) := hc.range_finite.fintype
  let F := ∏ a : orbit G b, (X - C a.val)
  have hf (g : G) : g • F = F := by
    unfold F
    rw [Polynomial.smul_eq_map B g,Polynomial.map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun a => ?_
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have he : (F.map u).eval (v b) = 0 := by
    rw [agreement_map u v h F hf]
    unfold F
    rw [Polynomial.map_prod,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨b,mem_orbit_self b⟩ : orbit G b)) (by simp)
  unfold F at he
  simp only [Polynomial.map_prod,eval_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,eval_sub,eval_X,eval_C] at he
  obtain ⟨a,_,ha⟩ := Finset.prod_eq_zero_iff.mp he
  obtain ⟨g,hg⟩ := a.property
  exact ⟨g, (congrArg u hg).trans (sub_eq_zero.mp ha).symm⟩

omit [CompactSpace G] in
theorem lc_polynomial (hc : ∀ b : B, IsLocallyConstant fun g : G => g • b) (f : B[X]) :
    IsLocallyConstant fun g : G => g • f := by
  induction f using Polynomial.induction_on' with
  | add f g a b =>
    simp only [smul_add]
    exact a.comp₂ b (· + ·)
  | monomial i b =>
    simp only [← C_mul_X_pow_eq_monomial,smul_mul',smul_C,smul_pow',smul_X]
    exact (hc b).comp fun x => C x * X ^ i

theorem point_transitive (hc : ∀ b : B, IsLocallyConstant fun g : G => g • b)
    (u v : B →+* k) (h : ∀ b : B, (∀ g : G, g • b = b) → u b = v b) :
    ∃ g : G, ∀ b, u (g • b) = v b := by
  classical
  let T (b : B) := {g : G | u (g • b) = v b}
  have hT (b : B) : IsClosed (T b) := ((hc b).comp u).isClosed_fiber _
  suffices he : ∀ s : Finset B, (Set.univ ∩ ⋂ b ∈ s, T b).Nonempty by
    obtain ⟨g,_,hg⟩ := isCompact_univ.inter_iInter_nonempty T hT he
    exact ⟨g,Set.mem_iInter.mp hg⟩
  intro s
  let e := Fintype.equivFin s
  let f := ∑ b : s, C b.val * X ^ (e b).val
  have hf (b : s) : f.coeff (e b).val = b.val := by
    simp [f,Fin.val_inj]
  obtain ⟨g,hg⟩ := agreement_orbit (mapRingHom u) (mapRingHom v)
    (agreement_map u v h) f (lc_polynomial hc f)
  refine ⟨g,Set.mem_univ _,Set.mem_iInter₂.mpr fun b hb => ?_⟩
  change (g • f).map u = f.map v at hg
  have hh := congrArg (fun p : k[X] => p.coeff (e ⟨b,hb⟩).val) hg
  change u (g • b) = v b
  simpa only [coeff_map, coeff_smul,hf] using hh

end PrimeLift

/- # Residue maps on the absolute integers, and lifts of Frobenius -/

namespace PrimeLift
open NumberField IntermediateField

instance prime_fact (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

abbrev Integers := 𝓞 Omega
abbrev Residue (q : Nat.Primes) := AlgebraicClosure (ZMod q.val)
abbrev Good (p : ℕ) := {q : Nat.Primes // p ∣ q.val - 1}

theorem locally_constant_action {G X : Type} [Group G] [MulAction G X]
    [TopologicalSpace G] [IsTopologicalGroup G] (x : X)
    (h : IsOpen (MulAction.stabilizer G x : Set G)) :
    IsLocallyConstant fun g : G => g • x := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have H := h.preimage (continuous_const.mul continuous_id : Continuous fun a => g⁻¹ * a)
  exact (H.eventually_mem (x := g) (by simp)).mono fun a ha =>
    (inv_smul_eq_iff.mp (show g⁻¹ • a • x = x by rw [← mul_smul]; exact ha))

theorem lc_omega (x : Omega) : IsLocallyConstant fun g : Absolute => g x :=
  locally_constant_action x (stabilizer_isOpen_of_isIntegral x)

theorem lc_integers (x : Integers) : IsLocallyConstant fun g : Absolute => g • x := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  exact ((lc_omega x).eventually_eq g).mono fun a ha => RingOfIntegers.ext ha

theorem fixed_integer (x : Integers) (h : ∀ g : Absolute, g • x = x) :
    ∃ a : ℤ, (a : Integers) = x := by
  have hmem : (x : Omega) ∈ (⊥ : IntermediateField ℚ Omega) := by
    rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
    exact fun g _ => congrArg RingOfIntegers.val (h g)
  obtain ⟨a,ha⟩ := mem_bot.mp hmem
  have hi : IsIntegral ℤ a := IsIntegral.tower_bot (algebraMap ℚ Omega).injective
    (by rw [ha]; exact x.property)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨z,RingOfIntegers.ext ?_⟩
  rw [← ha,← hz]
  simp

theorem exists_residue (q : Nat.Primes) : Nonempty (Integers →+* Residue q) := by
  obtain ⟨v,_⟩ := RegularProducts.extend_point (B := Integers) (algebraMap ℤ (Residue q))
  exact ⟨v⟩

noncomputable def residue (q : Nat.Primes) : Integers →+* Residue q :=
  (exists_residue q).some

theorem lift_frobenius (q : Nat.Primes) :
    ∃ g : Absolute, ∀ x, residue q (g • x) = residue q x ^ q.val := by
  let v := (frobenius (Residue q) q.val).comp (residue q)
  apply point_transitive lc_integers (residue q) v
  intro b hb
  obtain ⟨z,rfl⟩ := fixed_integer b hb
  rw [map_intCast,map_intCast]

end PrimeLift

/- # Lifting a finite-level residue condition through the absolute Galois group -/

namespace PrimeLift
open NumberField IntermediateField

abbrev FieldPart := IntermediateField ℚ Omega

theorem lift_with_residue (K : FieldPart) [Normal ℚ K] (s : Gal(K/ℚ))
    {k : Type} [Field k] (v w : Integers →+* k)
    (h : ∀ (g : Absolute), AlgEquiv.restrictNormalHom K g = s →
      ∀ x : Integers, (x : Omega) ∈ K → v (g • x) = w x) :
    ∃ g : Absolute, AlgEquiv.restrictNormalHom K g = s ∧ ∀ x, v (g • x) = w x := by
  obtain ⟨a,ha⟩ := AlgEquiv.restrictNormalHom_surjective Omega s
  let H := K.fixingSubgroup
  let : CompactSpace H := isCompact_iff_compactSpace.mp
    (InfiniteGalois.fixingSubgroup_isClosed K).isCompact
  have hc (x : Integers) : IsLocallyConstant fun g : H => g • x :=
    (lc_integers x).comp_continuous continuous_subtype_val
  let u := v.comp (MulSemiringAction.toRingHom Absolute Integers a)
  have he (x : Integers) (hx : ∀ g : H, g • x = x) : u x = w x := by
    apply h a ha x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K,mem_fixedField_iff]
    exact fun g hg => congrArg RingOfIntegers.val (hx ⟨g,hg⟩)
  obtain ⟨b,hb⟩ := point_transitive hc u w he
  refine ⟨a*b.val,?_,fun x => by rw [mul_smul]; exact hb x⟩
  have hm : b.val ∈ (AlgEquiv.restrictNormalHom K (K₁ := Omega) (F := ℚ)).ker := by
    rw [K.restrictNormalHom_ker]; exact b.property
  rw [map_mul,MonoidHom.mem_ker.mp hm,mul_one,ha]

theorem lc_hom_of_open_ker {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] (f : G →* H) (h : IsOpen (f.ker : Set G)) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have H := h.preimage (continuous_const.mul continuous_id : Continuous fun a => g⁻¹ * a)
  refine (H.eventually_mem (x := g) (by simp)).mono fun a ha => ?_
  have h' : f (g⁻¹ * a) = 1 := ha
  rw [map_mul,map_inv,inv_mul_eq_one] at h'
  exact h'.symm

theorem lc_restrict (K : FieldPart) [FiniteDimensional ℚ K] [Normal ℚ K] :
    IsLocallyConstant (AlgEquiv.restrictNormalHom K : Absolute →* Gal(K/ℚ)) :=
  lc_hom_of_open_ker _ (by rw [K.restrictNormalHom_ker]; exact K.fixingSubgroup_isOpen)

theorem exists_cyclotomic_generator (q : Nat.Primes) :
    ∃ z : Omega, IsPrimitiveRoot z q.val :=
  HasEnoughRootsOfUnity.exists_primitiveRoot _ _

end PrimeLift

/- # Residue maps on prime cyclotomic integers -/

namespace PrimeLift
open NumberField IntermediateField

variable {q : Nat.Primes} {K : FieldPart}

theorem reduce_root (v : Integers →+* Residue q) {x : Integers} (hx : x^q.val = 1) :
    v x = 1 := by
  have h0 : (v x - 1) ^ q.val = 0 := by
    rw [sub_pow_char,← map_pow,hx,map_one,one_pow,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)

theorem cyclotomic_same [IsCyclotomicExtension {q.val} ℚ K]
    (v w : Integers →+* Residue q) (x : Integers) (hx : (x : Omega) ∈ K) : v x = w x := by
  let z := IsCyclotomicExtension.zeta q.val ℚ K
  have hz : IsPrimitiveRoot z q.val := IsCyclotomicExtension.zeta_spec _ _ _
  have ht : @IsCyclotomicExtension {q.val} ℚ K _ _ DivisionRing.toRatAlgebra := by
    rw [show (@DivisionRing.toRatAlgebra K _ _) = (inferInstance : Algebra ℚ K) from Subsingleton.elim _ _]
    exact inferInstance
  have hc := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime hz
  let a : K := ⟨x,hx⟩
  have hi : IsIntegral ℤ a := IsIntegral.tower_bot (algebraMap K Omega).injective x.property
  obtain ⟨y,hy⟩ := hc.isIntegral_iff.mp hi
  let S (a : K) := ∃ b : Integers, (b : Omega) = (a : Omega) ∧ v b = w b
  have hs : S a := by
    rw [← hy]
    obtain ⟨u,hu⟩ := y
    change S u
    clear hy
    induction hu using Algebra.adjoin_induction with
    | mem t ht =>
      have he := Set.mem_singleton_iff.mp ht; subst t
      let b : Integers := ⟨z,(hz.isIntegral q.property.pos).algebraMap⟩
      have hb : b ^ q.val = 1 := RingOfIntegers.ext (by
        change (algebraMap K Omega z)^q.val = 1
        rw [← map_pow,hz.pow_eq_one,map_one])
      exact ⟨b,rfl,(reduce_root v hb).trans (reduce_root w hb).symm⟩
    | algebraMap n =>
      exact ⟨n,by simp,by rw [map_intCast,map_intCast]⟩
    | add a b _ _ ih jh =>
      obtain ⟨r,hr,he⟩ := ih
      obtain ⟨s,hs,hf⟩ := jh
      exact ⟨r+s,by simp [hr,hs],by rw [map_add,map_add,he,hf]⟩
    | mul a b _ _ ih jh =>
      obtain ⟨r,hr,he⟩ := ih
      obtain ⟨s,hs,hf⟩ := jh
      exact ⟨r*s,by simp [hr,hs],by rw [map_mul,map_mul,he,hf]⟩
  obtain ⟨b,hb,he⟩ := hs
  exact (show b = x from RingOfIntegers.ext hb) ▸ he

theorem cyclotomic_inertia [IsCyclotomicExtension {q.val} ℚ K] [Normal ℚ K]
    (s : Gal(K/ℚ)) :
    ∃ g : Absolute, AlgEquiv.restrictNormalHom K g = s ∧
      ∀ x : Integers, residue q (g • x) = residue q x := by
  refine lift_with_residue K s _ _ (fun g _ x hx => ?_)
  exact cyclotomic_same ((residue q).comp (MulSemiringAction.toRingHom Absolute Integers g))
    (residue q) x hx

end PrimeLift

/- # Torsion prime to the residue characteristic is detected by reduction -/

namespace PrimeLift
open NumberField IntermediateField

theorem torsion_rigidity {B k : Type} [CommRing B] [IsDomain B] [Field k]
    (v : B →+* k) {m : ℕ} (hm : (m : k) ≠ 0) {x y : B}
    (hx : x^m = 1) (hy : y^m = 1) (he : v x = v y) : x = y := by
  have hp : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by rw [h,Nat.cast_zero]))
  have eq : x^(m-1) * x = 1 := by rw [← pow_succ,Nat.sub_add_cancel hp,hx]
  let z := x^(m-1) * y
  have hz : z^m = 1 := by unfold z; rw [mul_pow,pow_right_comm,hx,hy,one_pow,one_mul]
  have hv : v z = 1 := by
    unfold z
    rw [map_mul,← he,← map_mul,eq,map_one]
  have ho : z = 1 := by
    by_contra hn
    have h := geom_sum_mul z m
    rw [hz,sub_self] at h
    have hs := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)
    apply hm
    simpa [hv] using congrArg v hs
  calc
    x = z * x := (by rw [ho,one_mul])
    _ = y := by unfold z; rw [mul_right_comm,eq,one_mul]

def Inert (q : Nat.Primes) (g : Absolute) : Prop :=
  ∀ x : Integers, residue q (g • x) = residue q x

theorem Inert.fixes {q : Nat.Primes} {g : Absolute} (hg : Inert q g)
    {m : ℕ} (hm : ¬ q.val ∣ m) {z : Omega} (hz : IsPrimitiveRoot z m) :
    g z = z := by
  have hp : 0 < m := Nat.pos_of_ne_zero (fun h => hm (h.symm ▸ dvd_zero _))
  let x : Integers := ⟨z,hz.isIntegral hp⟩
  have hx : x ^ m = 1 := RingOfIntegers.ext (by
    change (algebraMap Integers Omega) (x^m) = (algebraMap Integers Omega) 1
    rw [map_pow,map_one]; exact hz.pow_eq_one)
  have he := torsion_rigidity (residue q) (mt (CharP.cast_eq_zero_iff _ q.val m).mp hm)
    (x := g • x) (by rw [← smul_pow',hx,smul_one]) hx (hg x)
  exact congrArg RingOfIntegers.val he

theorem Inert.cyclo_off {q r : Nat.Primes} {g : Absolute} (hg : Inert q g)
    (h : q ≠ r) {z : Omega} (hz : IsPrimitiveRoot z r.val)
    [Normal ℚ ℚ⟮z⟯] :
    AlgEquiv.restrictNormalHom ℚ⟮z⟯ g = 1 := by
  have hd : ¬ q.val ∣ r.val :=
    fun he => h (Nat.Primes.coe_nat_injective ((Nat.prime_dvd_prime_iff_eq q.property r.property).mp he))
  change g ∈ (AlgEquiv.restrictNormalHom ℚ⟮z⟯ (F := ℚ) (K₁ := Omega)).ker
  rw [IntermediateField.restrictNormalHom_ker,IntermediateField.mem_fixingSubgroup_iff]
  exact (forall_mem_adjoin_smul_eq_self_iff ℚ g).mpr
    (fun u hu => by obtain rfl := Set.mem_singleton_iff.mp hu; exact hg.fixes hd hz)

end PrimeLift

/- # Cyclotomic characters, normalized on an absolute inertia element -/

namespace PrimeLift
open NumberField IntermediateField

theorem choice_at_prime (q : Nat.Primes) :
    ∃ (g : Absolute) (χ : Absolute →* Cycle (q.val-1)),
      Inert q g ∧ IsLocallyConstant χ ∧ χ g = gen (q.val-1) ∧
      ∀ r : Nat.Primes, r ≠ q → ∀ a : Absolute, Inert r a → χ a = 1 := by
  obtain ⟨z,hz⟩ := exists_cyclotomic_generator q
  let K := ℚ⟮z⟯
  let : IsCyclotomicExtension {q.val} ℚ K :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q.val} ℚ K
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {q.val} ℚ K
  let e := IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat q.property.pos)
  let : IsCyclic Gal(K/ℚ) := e.isCyclic.mpr inferInstance
  obtain ⟨s,hs⟩ := IsCyclic.exists_generator (α := Gal(K/ℚ))
  have hc : Nat.card Gal(K/ℚ) = q.val-1 := by
    rw [Nat.card_congr e.toEquiv,Nat.card_units,Nat.card_zmod]
  let l := zmodMulEquivOfGenerator hs hc
  let res : Absolute →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  obtain ⟨g,hg,hv⟩ := cyclotomic_inertia (q := q) (K := K) s
  refine ⟨g,l.symm.toMonoidHom.comp res,hv,(lc_restrict K).comp l.symm,?_,?_⟩
  · change l.symm (AlgEquiv.restrictNormalHom K g) = _
    rw [hg, MulEquiv.symm_apply_eq]
    exact (zmodMulEquivOfGenerator_apply_ofAdd_one hs hc).symm
  · intro r hr a ha
    have h : res a = 1 := ha.cyclo_off hr hz
    rw [MonoidHom.comp_apply,h,map_one]

noncomputable def tau (q : Nat.Primes) : Absolute := (choice_at_prime q).choose
noncomputable def sigma (q : Nat.Primes) : Absolute := (lift_frobenius q).choose

theorem tau_inert (q : Nat.Primes) : Inert q (tau q) :=
  (choice_at_prime q).choose_spec.choose_spec.1

theorem sigma_frob (q : Nat.Primes) (x : Integers) :
    residue q (sigma q • x) = residue q x ^ q.val :=
  (lift_frobenius q).choose_spec x

noncomputable def places (p : ℕ) : Places Absolute (Good p) :=
  ⟨fun t => tau t.val,fun t => sigma t.val⟩

theorem isolated_at {p m : ℕ} (t : Good p) (ht : m ∣ t.val.val-1) :
    Isolated (places p) m t := by
  obtain ⟨χ,_,hc,h1,h0⟩ := (choice_at_prime t.val).choose_spec
  let f := ZMod.castHom ht (ZMod m)
  refine ⟨fun a => f (χ a).toAdd,hc.comp (fun x => f x.toAdd),?_,?_,?_⟩
  · intro a b
    dsimp only
    rw [map_mul]
    exact map_add f (χ a).toAdd (χ b).toAdd
  · change f (χ ((choice_at_prime t.val).choose)).toAdd = 1
    rw [h1]
    exact map_one f
  · intro u hu
    change f (χ (tau u.val)).toAdd = 0
    rw [h0 _ (fun e => hu (Subtype.ext e)) _ (tau_inert u.val)]
    exact map_zero f

end PrimeLift

/- # Finite support of inertia on continuous finite quotients -/

namespace PrimeLift
open NumberField

theorem finite_zero_primes (x : Integers) (hx : x ≠ 0) :
    {q : Nat.Primes | residue q x = 0}.Finite := by
  obtain ⟨a,d,hd,he⟩ := IsAlgebraic.exists_smul_eq_mul (1 : Integers)
    (Algebra.IsIntegral.isIntegral (R := ℤ) x).isAlgebraic (mem_nonZeroDivisors_of_ne_zero hx)
  refine ((Set.finite_Iic d.natAbs).preimage (f := fun q : Nat.Primes => q.val)
    Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro q hq
  have h : (d : Residue q) = 0 := by
    have hf := congrArg (residue q) he
    simpa [zsmul_eq_mul,show residue q x = 0 from hq] using hf
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
    (Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff _ q.val d).mp h))

theorem integer_multiple (x : Omega) :
    ∃ (d : ℤ) (a : Integers), d ≠ 0 ∧ d * x = (a : Omega) := by
  obtain ⟨d,hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) x (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  rw [Submonoid.smul_def,zsmul_eq_mul] at hd
  exact ⟨d,⟨_,hd⟩,nonZeroDivisors.ne_zero d.property,rfl⟩

theorem integer_ext {g : Absolute} (h : ∀ a : Integers, g • a = a) : g = 1 := by
  ext x
  obtain ⟨d,a,hd,he⟩ := integer_multiple x
  apply mul_left_cancel₀ (show (d : Omega) ≠ 0 from Int.cast_ne_zero.mpr hd)
  change (d : Omega) * g x = d * x
  rw [← map_intCast g d,← map_mul,he,map_intCast,he]
  exact congrArg RingOfIntegers.val (h a)

theorem finite_ramification {X : Type} (f : Absolute → X) (hf : IsLocallyConstant f) :
    {q : Nat.Primes | ∃ g, Inert q g ∧ f g ≠ f 1}.Finite := by
  classical
  let I := {z : Integers × Integers // z.1 ≠ z.2}
  let U (i : I) := {g : Absolute | g • i.val.1 = i.val.2}
  have hc := (hf.isOpen_fiber (f 1)).isClosed_compl.isCompact
  have hs : {g | f g = f 1}ᶜ ⊆ ⋃ i, U i := by
    intro g hg
    have hn : ¬ ∀ x : Integers, g • x = x := fun h => hg (congrArg f (integer_ext h))
    obtain ⟨x,hx⟩ := not_forall.mp hn
    exact Set.mem_iUnion.mpr ⟨⟨(x,g • x),Ne.symm hx⟩,rfl⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun i => (lc_integers _).isOpen_fiber _) hs
  refine (s.finite_toSet.biUnion (fun i _ => finite_zero_primes (i.val.1 - i.val.2)
    (sub_ne_zero.mpr i.property))).subset ?_
  rintro q ⟨g,hg,h⟩
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hs h)
  refine Set.mem_iUnion₂.mpr ⟨i,hi,?_⟩
  change residue q (i.val.1 - i.val.2) = 0
  rw [map_sub,← show g • i.val.1 = i.val.2 from he,hg i.val.1,sub_self]

end PrimeLift

/- # Realizing the required tame characters over the rationals -/

namespace PrimeLift

variable (p : ℕ) [hp : Fact p.Prime]

theorem many_places (k : ℕ) : {t : Good p | p^k ∣ t.val.val - 1}.Infinite := by
  intro hf
  obtain ⟨n,hn⟩ := (hf.image (fun t : Good p => t.val.val)).bddAbove
  obtain ⟨q,hq,hqn,hm⟩ := Nat.exists_prime_gt_modEq_one n (pow_ne_zero (k+1) hp.out.ne_zero)
  have hd : p^(k+1) ∣ q-1 := (Nat.modEq_iff_dvd' hq.one_le).mp hm.symm
  let t : Good p := ⟨⟨q,hq⟩,(dvd_pow_self _ (Nat.succ_ne_zero k)).trans hd⟩
  have hh : p^k ∣ q-1 := (pow_dvd_pow p (Nat.le_succ k)).trans hd
  exact hqn.not_ge (hn (show q ∈ _ from ⟨t,hh,rfl⟩))

theorem tame : Tame (places p) p := by
  constructor
  · intro G _ _ _ f hf
    refine ((finite_ramification f hf).preimage (f := fun t : Good p => t.val)
      Subtype.val_injective.injOn).subset ?_
    intro t ht
    exact ⟨tau t.val,tau_inert _,fun h => ht (h.trans (map_one f))⟩
  · exact fun t => isolated_at t t.property
  · intro k n
    let e := (many_places p k).natEmbedding _
    refine ⟨fun i => (e i.val).val,fun _ _ h =>
      Fin.ext (e.injective (Subtype.ext h)),fun j => isolated_at _ (e j.val).property⟩

theorem p_realization (h : FiniteDefects (places p) p) (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup p P) : InverseGalois.IsRealizable ℚ P :=
  conditional (tame p) h P hP

end PrimeLift

/- # First-order coordinates at a nonzero prime of a Dedekind domain -/

namespace TameInertia
variable {A : Type} [CommRing A]

theorem cancel_unit (P : Ideal A) [hm : P.IsMaximal] {a x : A} (ha : a ∉ P)
    (n : ℕ) (h : a * x ∈ P^n) : x ∈ P^n := by
  have ht : P ⊔ Ideal.span {a} = ⊤ := by
    by_contra hn
    have he := hm.eq_of_le hn (show P ≤ P ⊔ Ideal.span {a} from le_sup_left)
    exact ha ((P.span_singleton_le_iff_mem).mp (he.symm ▸ le_sup_right))
  have h1 : 1 ∈ P^n ⊔ Ideal.span {a} := by
    rw [Ideal.pow_sup_eq_top ht]; exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h1
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [show x = x*(u+a*b) by rw [he,mul_one],mul_add,show x*(a*b) = b*(a*x) by ring]
  exact (P^n).add_mem ((P^n).mul_mem_left x hu) ((P^n).mul_mem_left b h)

structure Parameter (P : Ideal A) where
  t : A
  mem : t ∈ P
  out : t ∉ P^2
  lift : ∀ x ∈ P, ∃ a : A, x-a*t ∈ P^2

theorem parameter [IsDedekindDomain A] (P : Ideal A) [hm : P.IsMaximal] (hP : P ≠ ⊥) :
    Nonempty (Parameter P) := by
  have hn : P ≠ 0 := hP
  obtain ⟨t,ht⟩ := IsDedekindDomain.exists_sup_span_eq
    (show P^2 ≤ P from Ideal.pow_le_self (by decide)) (pow_ne_zero _ hn)
  have he : t ∈ P := (P.span_singleton_le_iff_mem).mp (le_sup_right.trans ht.le)
  refine ⟨⟨t,he,?_,?_⟩⟩
  · intro h
    rw [sup_eq_left.mpr ((P^2).span_singleton_le_iff_mem.mpr h),pow_two] at ht
    have he : P = 1 := mul_left_cancel₀ hn (ht.trans (mul_one P).symm)
    exact hm.ne_top (he.trans Ideal.one_eq_top)
  · intro x hx
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (ht.symm ▸ hx : x ∈ P^2 ⊔ Ideal.span {t})
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨a,by rw [← he,mul_comm a,add_sub_cancel_right]; exact hu⟩

theorem Parameter.unique {P : Ideal A} [P.IsMaximal] (u : Parameter P)
    {x a b : A} (ha : x - a*u.t ∈ P^2) (hb : x - b*u.t ∈ P^2) : a-b ∈ P := by
  by_contra h
  apply u.out
  apply cancel_unit P h
  rw [show (a-b)*u.t = (x-b*u.t)-(x-a*u.t) by ring]
  exact (P^2).sub_mem hb ha

end TameInertia

/- # Scalar action on the cotangent line -/

namespace TameInertia
variable {A G : Type} [CommRing A] [Group G] [MulSemiringAction G A] {P : Ideal A}

def TrivialResidue (P : Ideal A) (g : G) : Prop := ∀ x : A, g • x - x ∈ P

def First (P : Ideal A) (g : G) (a : A) : Prop := ∀ x ∈ P, g • x - a*x ∈ P^2

theorem power_mem {g : G} (h : ∀ x ∈ P, g • x ∈ P) {n : ℕ} {x : A}
    (hx : x ∈ P^n) : g • x ∈ P^n := by
  let f := MulSemiringAction.toRingHom G A g
  have hm : P.map f ≤ P := Ideal.map_le_iff_le_comap.mpr (fun x hx => h x hx)
  have hm' : (P^n).map f ≤ P^n := by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hm n
  exact hm' (Ideal.mem_map_of_mem f hx)

theorem TrivialResidue.mem {g : G} (h : TrivialResidue P g) (x : A) (hx : x ∈ P) :
    g • x ∈ P := by simpa using P.add_mem (h x) hx

theorem TrivialResidue.first (u : Parameter P) {g : G} (h : TrivialResidue P g) :
    ∃ a : A, First P g a := by
  obtain ⟨a,ha⟩ := u.lift _ (h.mem u.t u.mem)
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨b,hb⟩ := u.lift _ hx
  have he : g • x - a*x =
      g • (x-b*u.t) - a*(x-b*u.t) + (g • b-b)*(g • u.t) + b*(g • u.t - a*u.t) := by
    rw [smul_sub,smul_mul']
    ring
  rw [he]
  have hm : (g • b-b)*(g • u.t) ∈ P^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (h b) (h.mem _ u.mem)
  exact (P^2).add_mem ((P^2).add_mem ((P^2).sub_mem (power_mem h.mem hb)
    ((P^2).mul_mem_left _ hb)) hm) ((P^2).mul_mem_left _ ha)

theorem First.mul {g f : G} {a b : A} (ha : First P g a) (hb : First P f b)
    (hf : TrivialResidue P f) : First P (g*f) (a*b) := by
  intro x hx
  rw [mul_smul,show g • f • x - a*b*x =
    (g • f • x - a*(f • x)) + a*(f • x - b*x) by ring]
  exact (P^2).add_mem (ha _ (hf.mem _ hx)) ((P^2).mul_mem_left _ (hb _ hx))

theorem First.one : First P (1 : G) 1 := by
  intro x hx
  simp

theorem First.conjugate {g f s : G} {a : A} (ha : First P g a)
    (hs : ∀ x : A, s • x ∈ P ↔ x ∈ P) (he : s*g = f*s) : First P f (s • a) := by
  intro y hy
  let x := s⁻¹ • y
  have heq : s • x = y := smul_inv_smul _ _
  have hx : x ∈ P := (hs _).mp (heq.symm ▸ hy)
  have hm := power_mem (fun x hx => (hs x).mpr hx) (ha _ hx)
  rwa [smul_sub,smul_mul',← mul_smul,he,mul_smul,heq] at hm

end TameInertia

/- # A finite automorphism trivial on the first two layers -/

namespace TameInertia
variable {A G : Type} [CommRing A] [Group G] [MulSemiringAction G A] {P : Ideal A}
    {g : G}

theorem improves (ht : TrivialResidue P g) (hf : First P g 1)
    (n : ℕ) (x : A) (h : x ∈ P^n) : g • x - x ∈ P^(n+1) := by
  induction n generalizing x with
  | zero => simpa using ht x
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro a ha b hb
      rw [smul_mul',show (g • a)*(g • b)-a*b =
        (g • a-a)*(g • b) + a*(g • b-b) by ring]
      apply Ideal.add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih _ ha) (ht.mem _ hb)
      · rw [show n+1+1=n+2 from rfl,pow_add]
        exact Ideal.mul_mem_mul ha (by simpa only [one_mul] using hf b hb)
    · intro a b ha hb
      rw [smul_add,add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

theorem finite_order [IsDomain A] [IsNoetherianRing A] [P.IsMaximal]
    (ht : TrivialResidue P g) (hf : First P g 1)
    {m : ℕ} (hm : (m : A) ∉ P) (he : g^m = 1) (x : A) : g • x = x := by
  have h (n : ℕ) (a : A) : g • a-a ∈ P^n := by
    induction n generalizing a with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      have step (j : ℕ) : g^j • a - a - j * (g • a - a) ∈ P^(n+1) := by
        induction j with
        | zero => simp
        | succ j hj =>
          have hs : g^j • a - a ∈ P^n := by
            have hh := Ideal.pow_le_pow_right (I := P) (Nat.le_succ n) hj
            simpa using (P^n).add_mem hh ((P^n).mul_mem_left (j : A) (ih a))
          have hi := improves ht hf _ _ hs
          rw [smul_sub] at hi
          rw [pow_succ' g,mul_smul,Nat.cast_succ,show g • g^j • a - a - (j+1:A)*(g • a-a) =
            (g • g^j • a-g • a-(g^j • a-a))+(g^j • a-a-j*(g • a-a)) by ring]
          exact (P^(n+1)).add_mem hi hj
      have h' := step m
      rw [he,one_smul,sub_self,zero_sub,Ideal.neg_mem_iff] at h'
      exact cancel_unit _ hm _ h'
  have hx : g • x-x ∈ ⨅ n : ℕ, P^n := by simpa only [Submodule.mem_iInf] using (fun n => h n x)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ ‹P.IsMaximal›.ne_top,Ideal.mem_bot] at hx
  exact sub_eq_zero.mp hx

end TameInertia

/- # Cyclicity of tame inertia and the Frobenius action -/

namespace TameInertia
variable {A G k : Type} [CommRing A] [IsDedekindDomain A]
    [Group G] [MulSemiringAction G A] [FaithfulSMul G A] [Field k]

theorem cyclic (v : A →+* k) (hP : RingHom.ker v ≠ ⊥)
    (J : Subgroup G) [Finite J] (hj : (Nat.card J : k) ≠ 0)
    (ht : ∀ g ∈ J, ∀ a : A, v (g • a) = v a) :
    IsCyclic J ∧ ∀ (q : ℕ), 0 < q → ∀ s : G, (∀ a : A, v (s • a) = v a ^ q) →
      ∀ g : J, ∀ f : J, s*g.val = f.val*s → f = g^q := by
  let P := RingHom.ker v
  have hp : P.IsMaximal := (RingHom.ker_isPrime v).isMaximal hP
  obtain ⟨u⟩ := parameter P hP
  have hr (g : J) : TrivialResidue P g.val :=
    fun x => by change v _ = 0; rw [map_sub,ht _ g.property,sub_self]
  choose a ha using fun g : J => (hr g).first u
  have hu {g : G} {b c : A} (hb : First P g b) (hc : First P g c) : v b = v c :=
    sub_eq_zero.mp ((map_sub v b c).symm.trans (u.unique (hb u.t u.mem) (hc u.t u.mem)))
  let χ : J →* k := {
    toFun := fun g => v (a g)
    map_one' := (hu (ha 1) First.one).trans (map_one v)
    map_mul' := fun g f =>
      (hu (ha (g*f)) ((ha g).mul (ha f) (hr f))).trans (map_mul v _ _) }
  have hk (g : J) (h : χ g = 1) : g = 1 := by
    have h1 : First P g.val 1 := by
      intro x hx
      have hv : a g - 1 ∈ P := by
        change v (a g - 1) = 0
        rw [map_sub,map_one,show v (a g) = 1 from h,sub_self]
      rw [show g.val • x - 1*x = (g.val • x - a g*x) + (a g - 1)*x by ring,pow_two]
      exact (P*P).add_mem (by rw [← pow_two]; exact ha g x hx) (Ideal.mul_mem_mul hv hx)
    have hn : (Nat.card J : A) ∉ P := fun e =>
      hj ((map_natCast v _).symm.trans e)
    have he : g.val ^ Nat.card J = 1 :=
      congrArg Subtype.val (show g ^ Nat.card J = 1 from pow_card_eq_one')
    exact Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := A) fun x =>
      (finite_order (hr g) h1 hn he x).trans (one_smul G x).symm)
  have hin : Function.Injective χ := by
    intro g f he
    apply mul_inv_eq_one.mp
    apply hk
    rw [map_mul,he,← map_mul,mul_inv_cancel,map_one]
  refine ⟨isCyclic_of_injective_ringHom χ hin,?_⟩
  intro q hq s hs g f he
  have hs' (x : A) : s • x ∈ P ↔ x ∈ P := by
    change v (s • x) = 0 ↔ v x = 0
    rw [hs,pow_eq_zero_iff hq.ne']
  apply hin
  rw [map_pow]
  exact (hu (ha f) ((ha g).conjugate hs' he)).trans (hs _)

end TameInertia

/- # The smallest finite Galois field carrying a locally constant homomorphism -/

namespace PrimeLift
open NumberField IntermediateField

noncomputable abbrev restrict (K : FieldPart) [Normal ℚ K] : Absolute →* Gal(K/ℚ) :=
  AlgEquiv.restrictNormalHom K

theorem field_for {B : Type} [Group B] (f : Absolute →* B) (hf : IsLocallyConstant f) :
    ∃ (K : FieldPart) (_ : IsGalois ℚ K) (_ : FiniteDimensional ℚ K)
      (ρ : Gal(K/ℚ) →* B), Function.Injective ρ ∧ ∀ g : Absolute, ρ (restrict K g) = f g := by
  let H : ClosedSubgroup Absolute := ⟨f.ker,hf.isClosed_fiber 1⟩
  let : H.toSubgroup.Normal := f.normal_ker
  let K := fixedField H.toSubgroup
  have he : K.fixingSubgroup = f.ker := InfiniteGalois.fixingSubgroup_fixedField H
  let : IsGalois ℚ K := inferInstanceAs (IsGalois ℚ (fixedField H.toSubgroup))
  have hfd : FiniteDimensional ℚ K := (InfiniteGalois.isOpen_iff_finite K).mp (by
    rw [he]; exact hf.isOpen_fiber 1)
  let e : Absolute ⧸ f.ker ≃* Gal(K/ℚ) := InfiniteGalois.normalAutEquivQuotient H
  let i := e.symm.trans (QuotientGroup.quotientKerEquivRange f)
  refine ⟨K,inferInstance,hfd,f.range.subtype.comp i.toMonoidHom,
    Subtype.val_injective.comp i.injective,fun g => ?_⟩
  change (QuotientGroup.quotientKerEquivRange f (e.symm (e (QuotientGroup.mk g)))).val = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem integers_faithful (K : FieldPart) [FiniteDimensional ℚ K] :
    FaithfulSMul Gal(K/ℚ) (𝓞 K) := by
  let : NumberField K := NumberField.of_module_finite ℚ K
  constructor
  intro a b h
  have he (x : 𝓞 K) : a (x : K) = b (x : K) := congrArg RingOfIntegers.val (h x)
  ext x
  obtain ⟨r,s,_,hr⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [← hr,map_div₀,map_div₀,he r,he s]

noncomputable abbrev inc (K : FieldPart) := algebraMap (𝓞 K) Integers

theorem inc_equivariant (K : FieldPart) [Normal ℚ K] (g : Absolute) (x : 𝓞 K) :
    inc K (restrict K g • x) = g • inc K x :=
  RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply K g x)

theorem inc_range (K : FieldPart) (x : Integers) (hx : (x : Omega) ∈ K) :
    ∃ a : 𝓞 K, inc K a = x := by
  let a : K := ⟨x,hx⟩
  have hi : IsIntegral ℤ a := IsIntegral.tower_bot (algebraMap K Omega).injective x.property
  exact ⟨⟨a,hi⟩,rfl⟩

noncomputable abbrev at_field (K : FieldPart) (q : Nat.Primes) : 𝓞 K →+* Residue q :=
  (residue q).comp (inc K)

theorem at_field_action (K : FieldPart) [Normal ℚ K] (q : Nat.Primes)
    (g : Absolute) (x : 𝓞 K) :
    at_field K q (restrict K g • x) = residue q (g • inc K x) :=
  congrArg (residue q) (inc_equivariant K g x)

end PrimeLift

/- # Tame inertia in any locally constant finite image of the absolute Galois group -/

namespace PrimeLift
open NumberField IntermediateField

def inertia (q : Nat.Primes) : Subgroup Absolute where
  carrier := {g | Inert q g}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := by
    intro a b ha hb x
    rw [mul_smul,ha _,hb _]
  inv_mem' := by
    intro a ha x
    exact (ha (a⁻¹ • x)).symm.trans (by rw [smul_inv_smul])

theorem conjugate_inert {q : Nat.Primes} {a : Absolute} (h : Inert q a) :
    Inert q (sigma q * a * (sigma q)⁻¹) := by
  intro x
  rw [mul_smul,mul_smul,sigma_frob,h _,← sigma_frob,smul_inv_smul]

theorem ker_residue_ne_bot {A k : Type} [CommRing A] [CharZero A] [Field k]
    (v : A →+* k) (q : ℕ) [CharP k q] (hq : q ≠ 0) : RingHom.ker v ≠ ⊥ := by
  intro h
  have hm : (q : A) ∈ RingHom.ker v := by change v _ = 0; rw [map_natCast,CharP.cast_eq_zero k q]
  rw [h,Ideal.mem_bot] at hm
  exact Nat.cast_ne_zero.mpr hq hm

theorem absolute_cyclic {B : Type} [Group B] [Finite B] (f : Absolute →* B)
    (hf : IsLocallyConstant f) (q : Nat.Primes) (h : ¬ q.val ∣ Nat.card B) :
    (∃ t : Absolute, Inert q t ∧ ∀ g : Absolute, Inert q g →
      ∃ n : ℤ, (f t)^n = f g) ∧
    (∀ g : Absolute, Inert q g → f (sigma q) * f g = f g ^ q.val * f (sigma q)) := by
  obtain ⟨K,hg,hd,ρ,hρ,he⟩ := field_for f hf
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : FaithfulSMul Gal(K/ℚ) (𝓞 K) := integers_faithful K
  let J := (inertia q).map (restrict K)
  have hn : (Nat.card J : Residue q) ≠ 0 := by
    intro hh
    exact h (((CharP.cast_eq_zero_iff _ q.val _).mp hh).trans
      (J.card_subgroup_dvd_card.trans (Subgroup.card_dvd_of_injective ρ hρ)))
  have ht (g : Gal(K/ℚ)) (hg : g ∈ J) (x : 𝓞 K) :
      at_field K q (g • x) = at_field K q x := by
    obtain ⟨a,ha,rfl⟩ := hg
    rw [at_field_action]
    exact ha _
  obtain ⟨hc,hs⟩ := TameInertia.cyclic (at_field K q)
    (ker_residue_ne_bot _ q.val q.property.ne_zero) J hn ht
  constructor
  · obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := J)
    obtain ⟨u,hu,heq⟩ := t.property
    refine ⟨u,hu,fun g h => ?_⟩
    let a : J := ⟨restrict K g,⟨g,h,rfl⟩⟩
    obtain ⟨n,en⟩ := Subgroup.mem_zpowers_iff.mp (ht a)
    have hh : (restrict K u)^n = restrict K g := by rw [heq]; exact congrArg Subtype.val en
    exact ⟨n,by rw [← he,← he,← map_zpow,hh]⟩
  · intro g h
    let a : J := ⟨restrict K g,⟨g,h,rfl⟩⟩
    let b : J := ⟨restrict K (sigma q * g * (sigma q)⁻¹),
      ⟨_,conjugate_inert h,rfl⟩⟩
    have hσ (x : 𝓞 K) : at_field K q (restrict K (sigma q) • x) =
        at_field K q x ^ q.val := by rw [at_field_action,sigma_frob]; rfl
    have hcon : restrict K (sigma q)*a.val = b.val * restrict K (sigma q) := by
      unfold b a
      simp only [map_mul,map_inv,inv_mul_cancel_right]
    have hb := hs q.val q.property.pos _ hσ a b hcon
    rw [hb] at hcon
    rw [← he,← he,← map_mul ρ,← map_pow ρ,← map_mul ρ]
    exact congrArg ρ hcon

end PrimeLift

/- # Conjugation and generators in a finite p-image -/

namespace PrimeLift

variable {B : Type} [Group B] {p : ℕ} [hp : Fact p.Prime]

theorem forces_good (hB : IsPGroup p B) {s g : B} (hg : g ≠ 1)
    {q : ℕ} (hq : 0 < q) (hs : s*g = g^q*s) : p ∣ q - 1 := by
  have hh (n : ℕ) : s^n * g * (s^n)⁻¹ = g^(q^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ s, mul_inv_rev, show s^n*s*g*(s⁻¹*(s^n)⁻¹) =
        s^n*(s*g*s⁻¹)*(s^n)⁻¹ by group,hs,mul_inv_cancel_right,← conj_pow,
        ih,← pow_mul,← pow_succ]
  obtain ⟨k,hk⟩ := hB s
  have he := hh (p^k)
  rw [hk,one_mul,inv_one,mul_one] at he
  have hd : p ∣ q^(p^k) - 1 := by
    apply (hB.dvd_orderOf hg).trans
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel (b := g)
    rw [← pow_succ,Nat.sub_add_cancel (pow_pos hq _),← he,one_mul]
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub (pow_pos hq _),Nat.cast_pow,Nat.cast_one,ZMod.pow_card_pow] at hz
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hq,Nat.cast_one]; exact hz)

theorem p_root_mem (hB : IsPGroup p B) (S : Subgroup B)
    {x : B} {i : ℤ} (hi : ¬ (p : ℤ) ∣ i) (h : x^i ∈ S) : x ∈ S := by
  have hc := hp.out.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hi)
  have he : x ^ i.natAbs ∈ S := by
    cases i with
    | ofNat n => exact (show x ^ n ∈ S by simpa using h)
    | negSucc n =>
      have h' : (x ^ (n+1))⁻¹ ∈ S := by simpa using h
      exact S.inv_mem_iff.mp h'
  obtain ⟨y,hy⟩ := ((hB.to_subgroup S).powEquiv hc).surjective ⟨_,he⟩
  have hx : y.val = x := (hB.powEquiv hc).injective (congrArg Subtype.val hy)
  exact hx ▸ y.property

theorem p_cyclo_character {q : Nat.Primes} (h : p ∣ q.val - 1) :
    ∃ χ : Absolute →* Cycle p, IsLocallyConstant χ ∧ χ (tau q) = gen p := by
  obtain ⟨χ,_,hc,hχ,_⟩ := (choice_at_prime q).choose_spec
  let r := ZMod.castHom h (ZMod p)
  let F : Absolute →* Cycle p := MonoidHom.mk'
    (fun a => Multiplicative.ofAdd (r (χ a).toAdd)) (by
      intro a b
      rw [map_mul]
      exact congrArg Multiplicative.ofAdd (map_add r (χ a).toAdd (χ b).toAdd))
  refine ⟨F,hc.comp (fun x => Multiplicative.ofAdd (r x.toAdd)),?_⟩
  change Multiplicative.ofAdd (r (χ (choice_at_prime q).choose).toAdd) = _
  rw [hχ]
  exact congrArg Multiplicative.ofAdd (map_one r)

end PrimeLift

/- # One element generates the inertia of every finite p-image -/

namespace PrimeLift

variable {B : Type} [Group B] [Finite B] {p : ℕ} [hp : Fact p.Prime]
    {q : Nat.Primes}

theorem tame_at_good (hB : IsPGroup p B) (f : Absolute →* B) (hf : IsLocallyConstant f)
    (hq : q.val ≠ p) (h : p ∣ q.val - 1) (g : Absolute) (hg : Inert q g) :
    f g ∈ Subgroup.zpowers (f (tau q)) := by
  obtain ⟨χ,hχ,he⟩ := p_cyclo_character h
  have hpq : ¬ q.val ∣ p :=
    fun hh => hq ((Nat.prime_dvd_prime_iff_eq q.property hp.out).mp hh)
  have hn : ¬ q.val ∣ Nat.card (B × Cycle p) := by
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hB
    rw [Nat.card_prod,hn,cycle_card,← pow_succ]
    exact fun he => hpq (q.property.dvd_of_dvd_pow he)
  obtain ⟨⟨t,_,ht⟩,_⟩ := absolute_cyclic (f.prod χ) (hf.comp₂ hχ Prod.mk) q hn
  obtain ⟨i,hi⟩ := ht _ (tau_inert q)
  have h1 : χ t ^ i = gen p :=
    (map_zpow (MonoidHom.snd B (Cycle p)) _ _).symm.trans
      ((congrArg Prod.snd hi).trans he)
  have hc : ¬ (p : ℤ) ∣ i := by
    rintro ⟨a,rfl⟩
    have hh : (χ t)^p = 1 := by
      have hh : χ t ^ Nat.card (Cycle p) = 1 := pow_card_eq_one'
      rwa [cycle_card] at hh
    rw [zpow_mul,zpow_natCast,hh,one_zpow] at h1
    exact zero_ne_one (α := ZMod p) (congrArg Multiplicative.toAdd h1)
  have hm : f t ^ i = f (tau q) :=
    (map_zpow (MonoidHom.fst B (Cycle p)) _ _).symm.trans (congrArg Prod.fst hi)
  have hu := p_root_mem hB (Subgroup.zpowers (f (tau q))) hc
    (hm.symm ▸ Subgroup.mem_zpowers (f (tau q)) : f t ^ i ∈ Subgroup.zpowers (f (tau q)))
  obtain ⟨j,hj⟩ := ht g hg
  have hh : f t ^ j = f g :=
    (map_zpow (MonoidHom.fst B (Cycle p)) _ _).symm.trans (congrArg Prod.fst hj)
  rw [← hh]
  exact (Subgroup.zpowers _).zpow_mem hu _

theorem tame_at_any (hB : IsPGroup p B) (f : Absolute →* B) (hf : IsLocallyConstant f)
    (hq : q.val ≠ p) (g : Absolute) (hg : Inert q g) (hn : f g ≠ 1) :
    p ∣ q.val - 1 ∧ f g ∈ Subgroup.zpowers (f (tau q)) := by
  have hd : ¬ q.val ∣ Nat.card B := by
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hB
    rw [hn]
    exact fun he => hq ((Nat.prime_dvd_prime_iff_eq q.property hp.out).mp
      (q.property.dvd_of_dvd_pow he))
  have h := forces_good hB hn q.property.pos ((absolute_cyclic f hf q hd).2 g hg)
  exact ⟨h,tame_at_good hB f hf hq h g hg⟩

end PrimeLift

/- # Decomposition over a rational prime is generated by inertia and Frobenius -/

namespace PrimeLift
open NumberField IntermediateField

theorem frobenius_power {k : Type} [Field k] [Finite k]
    (q : ℕ) [Fact q.Prime] [CharP k q] (f : k →+* k) :
    ∃ n : ℕ, ∀ x : k, f x = x ^ q^n := by
  let : Algebra (ZMod q) k := ZMod.algebra k q
  have comm (z : ZMod q) : f (algebraMap (ZMod q) k z) = algebraMap (ZMod q) k z := by
    obtain ⟨i,rfl⟩ := ZMod.ringHom_surjective (Int.castRingHom (ZMod q)) z
    change f (algebraMap (ZMod q) k (i : ZMod q)) = algebraMap (ZMod q) k (i : ZMod q)
    rw [map_intCast,map_intCast]
  let a : k →ₐ[ZMod q] k := { f with commutes' := comm }
  obtain ⟨n,hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod q) k).surjective a
  refine ⟨n.val,fun x => ?_⟩
  change a x = _
  rw [← hn,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,ZMod.card,pow_iterate]

theorem residue_power {A k : Type} [CommRing A] [Field k] (v : A →+* k)
    [h : (RingHom.ker v).IsMaximal] [Finite (A ⧸ RingHom.ker v)]
    (q : ℕ) [Fact q.Prime] [CharP k q] (f : A →+* A)
    (hf : ∀ a : A, v a = 0 → v (f a) = 0) :
    ∃ n : ℕ, ∀ a, v (f a) = v a ^ q^n := by
  let P := RingHom.ker v
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  let : CharP (A ⧸ P) q := v.kerLift.charP v.kerLift_injective q
  let r := P.quotientMap (I := P) f (fun a ha => hf a ha)
  obtain ⟨n,hn⟩ := frobenius_power q r
  refine ⟨n,fun a => ?_⟩
  have he := congrArg v.kerLift (hn (Ideal.Quotient.mk P a))
  rwa [show r _ = Ideal.Quotient.mk P (f a) from rfl,map_pow,RingHom.kerLift_mk,
    RingHom.kerLift_mk] at he

theorem sigma_power (q : Nat.Primes) (n : ℕ) (x : Integers) :
    residue q (sigma q ^ n • x) = residue q x ^ (q.val ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_smul,sigma_frob,ih,← pow_mul,pow_succ]

theorem lift_inertia (K : FieldPart) [Normal ℚ K] (q : Nat.Primes)
    (s : Gal(K/ℚ)) (hs : ∀ a : 𝓞 K, at_field K q (s • a) = at_field K q a) :
    ∃ g : Absolute, Inert q g ∧ restrict K g = s := by
  have hh (g : Absolute) (hg : restrict K g = s)
      (x : Integers) (hx : (x : Omega) ∈ K) : residue q (g • x) = residue q x := by
    obtain ⟨a,rfl⟩ := inc_range K x hx
    rw [← at_field_action,hg,hs]
    rfl
  obtain ⟨g,hg,h⟩ := lift_with_residue K s _ _ hh
  exact ⟨g,h,hg⟩

theorem decomposition (K : FieldPart) [Normal ℚ K] [FiniteDimensional ℚ K]
    (q : Nat.Primes) (s : Gal(K/ℚ))
    (hs : ∀ a : 𝓞 K, at_field K q a = 0 → at_field K q (s • a) = 0) :
    ∃ (g : Absolute) (n : ℕ), Inert q g ∧ restrict K (g * sigma q ^ n) = s := by
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hm : (RingHom.ker (at_field K q)).IsMaximal :=
    (RingHom.ker_isPrime _).isMaximal (ker_residue_ne_bot _ q.val q.property.ne_zero)
  obtain ⟨n,hn⟩ := residue_power (at_field K q) q.val
    (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) s) hs
  let t := restrict K (sigma q ^ n)
  have he (x : 𝓞 K) : at_field K q (s • x) = at_field K q (t • x) := by
    unfold t
    rw [at_field_action,sigma_power]
    exact hn x
  obtain ⟨g,hg,h⟩ := lift_inertia K q (s*t⁻¹)
    (fun x => by rw [mul_smul,he,smul_inv_smul])
  exact ⟨g,n,hg,by rw [map_mul,h]; exact inv_mul_cancel_right _ _⟩

end PrimeLift

/- # A splitting on tame ramified decomposition groups -/

namespace PrimeLift
open NumberField IntermediateField

variable {P Q : Type} [Group P] [Group Q] {p m k : ℕ}

theorem cyclic_map [NeZero m] (x : P) (hx : x^m = 1) :
    ∃ l : Cycle m →* P, l (gen m) = x := by
  let l : Cycle m →* P := MonoidHom.mk' (fun a : Cycle m => x ^ a.toAdd.val)
    (fun a b => GaloisLift.valpow_add hx a.toAdd b.toAdd)
  refine ⟨l,?_⟩
  change x ^ (1 : ZMod m).val = x
  rw [ZMod.val_one_eq_one_mod,GaloisLift.pow_mod_period hx,pow_one]

variable [Finite Q] [hp : Fact p.Prime] {q : Nat.Primes} {u : Absolute →* Q}
    {χ : Absolute →* Cycle (p^k)}

theorem Admissible.local_lift (h : Admissible (places p) u χ)
    (hQ : IsPGroup p Q) (hu : IsLocallyConstant u) (hχ : IsLocallyConstant χ)
    (hqp : q.val ≠ p) (ha : ∃ g, Inert q g ∧ u.prod χ g ≠ 1)
    (D : Layer p P Q) (hex : ∀ x : P, x^(p^k) = 1) :
    ∃ l : Cycle (p^k) →* P,
      D.π (l (χ (sigma q))) = u (sigma q) ∧ ∀ g, Inert q g → D.π (l (χ g)) = u g := by
  have hf : IsLocallyConstant (u.prod χ) := hu.comp₂ hχ Prod.mk
  have hB := times_cycle Q hQ k
  obtain ⟨a,ha,hn⟩ := ha
  obtain ⟨hd,hm⟩ := tame_at_any hB _ hf hqp _ ha hn
  let t : Good p := ⟨q,hd⟩
  have hh : χ (tau q) = gen (p^k) ∧ ∃ j : ℤ, u (sigma q) = u (tau q)^j ∧
      χ (sigma q) = χ (tau q)^j := by
    rcases h t with h0|h1
    · have he : u.prod χ (tau q) = 1 := Prod.ext h0.1 h0.2
      obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hm
      exact (hn (hi.symm.trans (by rw [he,one_zpow]))).elim
    · exact h1
  obtain ⟨he,j,hj,hj'⟩ := hh
  obtain ⟨x,hx⟩ := D.onto (u (tau q))
  obtain ⟨l,hl⟩ := cyclic_map x (hex x)
  refine ⟨l,by rw [hj',he,map_zpow,hl,map_zpow,hx,hj],?_⟩
  intro g hg
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (tame_at_good hB _ hf hqp hd g hg)
  have hi' : χ (tau q)^i = χ g := (map_zpow (MonoidHom.snd Q (Cycle (p^k))) _ _).symm.trans
    (congrArg Prod.snd hi)
  rw [← hi',he,map_zpow,hl,map_zpow,hx]
  exact (map_zpow (MonoidHom.fst Q (Cycle (p^k))) _ _).symm.trans (congrArg Prod.fst hi)

theorem Admissible.lift_on_decomposition (h : Admissible (places p) u χ)
    (hQ : IsPGroup p Q) (hu : IsLocallyConstant u) (hχ : IsLocallyConstant χ)
    (hqp : q.val ≠ p) (ha : ∃ g, Inert q g ∧ u.prod χ g ≠ 1)
    (D : Layer p P Q) (hex : ∀ x : P, x^(p^k) = 1)
    (E : FieldPart) [Normal ℚ E] [FiniteDimensional ℚ E]
    (U : Gal(E/ℚ) →* Q) (X : Gal(E/ℚ) →* Cycle (p^k))
    (hU : ∀ g, U (restrict E g) = u g) (hX : ∀ g, X (restrict E g) = χ g) :
    ∃ l : Gal(E/ℚ) →* P, ∀ s, (∀ a : 𝓞 E,
      at_field E q a = 0 → at_field E q (s • a) = 0) → D.π (l s) = U s := by
  obtain ⟨l,hs,hl⟩ := h.local_lift hQ hu hχ hqp ha D hex
  refine ⟨l.comp X,fun s h => ?_⟩
  obtain ⟨g,n,hg,rfl⟩ := decomposition E q s h
  rw [MonoidHom.comp_apply,hX,hU,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,hl g hg,hs,
    map_mul,map_pow]

end PrimeLift

/- # Independence of the chosen residue map -/

namespace PrimeLift
open NumberField IntermediateField

theorem residue_conjugate (E : FieldPart) [IsGalois ℚ E] [FiniteDimensional ℚ E]
    (q : Nat.Primes) (v : 𝓞 E →+* Residue q) :
    ∃ s : Gal(E/ℚ), ∀ x, at_field E q (s • x) = v x := by
  have hc (x : 𝓞 E) : IsLocallyConstant fun g : Gal(E/ℚ) => g • x :=
    fun _ => isOpen_discrete _
  apply point_transitive hc
  intro x hx
  have ha (g : Absolute) : g • inc E x = inc E x := by rw [← inc_equivariant,hx]
  obtain ⟨z,hz⟩ := fixed_integer _ ha
  have he : (z : 𝓞 E) = x := by
    apply RingOfIntegers.ext
    apply (algebraMap E Omega).injective
    change (inc E (z : 𝓞 E) : Omega) = (inc E x : Omega)
    rw [map_intCast,hz]
  rw [← he,map_intCast,map_intCast]

section
variable {P Q G A k : Type} [Group P] [Group Q] [Group G] [CommRing A] [Field k]
    [MulSemiringAction G A] {p : ℕ}

def Local (D : Layer p P Q) (U : G →* Q) (v : A →+* k) : Prop :=
  (∀ g : G, (∀ a, v (g • a) = v a) → g = 1) ∨
    ∃ l : G →* P, ∀ s, (∀ a, v a = 0 → v (s • a) = 0) → D.π (l s) = U s

theorem Local.conjugate {D : Layer p P Q} {U : G →* Q} {v w : A →+* k}
    (h : Local D U v) (g : G) (he : ∀ x, v (g • x) = w x) : Local D U w := by
  have hr (s : G) (x : A) : v (MulAut.conj g s • x) = w (s • (g⁻¹ • x)) := by
    rw [MulAut.conj_apply,mul_smul,mul_smul,he]
  have hl (x : A) : w (g⁻¹ • x) = v x := by rw [← he,smul_inv_smul]
  rcases h with hu|⟨l,hl'⟩
  · left
    intro s hs
    apply (MulAut.conj g).injective
    rw [map_one]
    exact hu _ fun x => by rw [hr,hs,hl]
  · right
    obtain ⟨t,ht⟩ := D.onto (U g)
    refine ⟨(MulAut.conj t⁻¹).toMonoidHom.comp (l.comp (MulAut.conj g).toMonoidHom),
      fun s hs => ?_⟩
    have hd (x : A) (hx : v x = 0) : v (MulAut.conj g s • x) = 0 := by
      rw [hr]; exact hs _ ((hl x).trans hx)
    change D.π (t⁻¹ * l (MulAut.conj g s) * (t⁻¹)⁻¹) = _
    rw [map_mul,map_mul,hl' _ hd,MulAut.conj_apply,map_mul,map_mul,map_inv,inv_inv,map_inv,ht]
    group

end

end PrimeLift

/- # Carrying an admissible specialization on a bounded finite Galois extension -/

namespace PrimeLift
open NumberField IntermediateField

variable {P Q : Type} [Group P] [Group Q] {p k : ℕ}

def GoodReduction (E : FieldPart) (D : Layer p P Q) (U : Gal(E/ℚ) →* Q) : Prop :=
  ∀ q : Nat.Primes, q.val ≠ p → ∀ v : 𝓞 E →+* Residue q, Local D U v

variable [Finite Q] [hp : Fact p.Prime] {u : Absolute →* Q} {χ : Absolute →* Cycle (p^k)}

theorem Admissible.field (h : Admissible (places p) u χ)
    (hQ : IsPGroup p Q) (hu : IsLocallyConstant u) (hχ : IsLocallyConstant χ)
    (D : Layer p P Q) (hex : ∀ x : P, x^(p^k) = 1)
    {z : Omega} (hz : IsPrimitiveRoot z p) :
    ∃ (E : FieldPart) (_ : IsGalois ℚ E) (_ : FiniteDimensional ℚ E)
      (U : Gal(E/ℚ) →* Q),
      Nat.card Gal(E/ℚ) ≤ Nat.card Q * p^k * (p-1) ∧ z ∈ E ∧
      (∀ g, U (restrict E g) = u g) ∧ GoodReduction E D U ∧
      ∀ a : Absolute, u a = 1 → χ a = 1 → a z = z → restrict E a = 1 := by
  let K := ℚ⟮z⟯
  let : IsCyclotomicExtension {p} ℚ K := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  let f := (u.prod χ).prod (restrict K)
  have hf : IsLocallyConstant f := (hu.comp₂ hχ Prod.mk).comp₂ (lc_restrict K) Prod.mk
  obtain ⟨E,hE,he,ρ,hρ,hf⟩ := field_for f hf
  let b := (MonoidHom.fst _ _).comp ρ
  let U : Gal(E/ℚ) →* Q := (MonoidHom.fst _ _).comp b
  let X : Gal(E/ℚ) →* Cycle (p^k) := (MonoidHom.snd _ _).comp b
  have hU (g : Absolute) : U (restrict E g) = u g := congrArg (fun a => a.1.1) (hf g)
  have hX (g : Absolute) : X (restrict E g) = χ g := congrArg (fun a => a.1.2) (hf g)
  refine ⟨E,hE,he,U,?_,?_,hU,?_,?_⟩
  · let e := IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat hp.out.pos)
    apply (Nat.card_le_card_of_injective ρ hρ).trans
    rw [Nat.card_prod,Nat.card_prod,cycle_card,Nat.card_congr e.toEquiv,Nat.card_units,Nat.card_zmod]
  · rw [← InfiniteGalois.fixedField_fixingSubgroup E,mem_fixedField_iff]
    intro g hg
    have h1 : restrict E g = 1 := MonoidHom.mem_ker.mp (by rw [restrict,E.restrictNormalHom_ker]; exact hg)
    have ht : restrict K g = 1 := (congrArg Prod.snd (hf g)).symm.trans (by rw [h1,map_one]; rfl)
    have hk := MonoidHom.mem_ker.mpr ht
    rw [restrict,K.restrictNormalHom_ker] at hk
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hk _ (IntermediateField.mem_adjoin_simple_self _ _)
  · intro q hq v
    obtain ⟨s,hs⟩ := residue_conjugate E q v
    apply Local.conjugate (v := at_field E q) _ s hs
    by_cases ha : ∃ g, Inert q g ∧ u.prod χ g ≠ 1
    · exact Or.inr (h.lift_on_decomposition hQ hu hχ hq ha D hex E U X hU hX)
    · left
      intro a ha'
      obtain ⟨g,hg,rfl⟩ := lift_inertia E q a ha'
      have ht : u.prod χ g = 1 := by_contra fun hn => ha ⟨_,hg,hn⟩
      have hk : restrict K g = 1 := hg.cyclo_off (r := ⟨p,hp.out⟩)
        (fun e => hq (congrArg (fun r : Nat.Primes => r.val) e)) hz
      apply hρ
      rw [hf,map_one]
      exact Prod.ext ht hk
  · intro a ha hb hc
    have he : restrict K a = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [restrict,K.restrictNormalHom_ker,IntermediateField.mem_fixingSubgroup_iff]
      exact (forall_mem_adjoin_smul_eq_self_iff ℚ a).mpr
        (fun x hx => by obtain rfl := Set.mem_singleton_iff.mp hx; exact hc)
    apply hρ
    rw [hf,map_one]
    exact Prod.ext (Prod.ext ha hb) he

end PrimeLift

/- # Normalized sections and scalar factor sets -/

namespace PrimeLift

variable {p : ℕ} {Γ P Q : Type} [Group Γ] [Group P] [Group Q]

def Cocycle (c : Γ → Γ → ZMod p) : Prop :=
  (∀ g, c 1 g = 0) ∧ (∀ g, c g 1 = 0) ∧
  ∀ g h t, c g h + c (g*h) t = c h t + c g (h*t)

def cob (u : Γ → ZMod p) (g h : Γ) := u g + u h - u (g*h)

namespace Layer
variable (D : Layer p P Q)

theorem err_ker (u : Γ →* Q) {f : Γ → P} (hf : ∀ a, D.π (f a) = u a) (a b : Γ) :
    D.π (err f a b) = 1 := by
  rw [err,map_mul,map_inv,map_mul,hf,hf,hf,map_mul,mul_inv_cancel]

theorem same (u : Γ →* Q) {f g : Γ → P} (hf : ∀ a, D.π (f a) = u a)
    (hg : ∀ a, D.π (g a) = u a) (a b : Γ) :
    D.z (err f a b) - D.z (err g a b) =
      cob (fun x => D.z (f x * (g x)⁻¹)) a b := by
  let d (x : Γ) := f x * (g x)⁻¹
  have hd (x : Γ) : D.π (d x) = 1 := by unfold d; rw [map_mul,map_inv,hf,hg,mul_inv_cancel]
  have hm : err f a b * d (a*b) = d a * d b * err g a b := by
    have he : d a * d b * err g a b =
        d a * (d b * g a) * g b * (g (a*b))⁻¹ := by unfold err; group
    rw [he,D.central _ _ (hd b)]
    unfold d err
    group
  have he := congrArg D.z hm
  rw [D.add _ _ (D.err_ker u hf a b) (hd _),
    D.add _ _ (by rw [map_mul,hd,hd,one_mul]) (D.err_ker u hg a b),
    D.add _ _ (hd a) (hd b)] at he
  change _ = D.z (d a) + D.z (d b) - D.z (d (a*b))
  rw [sub_eq_sub_iff_add_eq_add]
  exact he

theorem obstruction_same [TopologicalSpace Γ] {f g : Γ → P}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) (u : Γ →* Q)
    (he : ∀ a, D.π (f a) = u a) (he' : ∀ a, D.π (g a) = u a) :
    obstruction D.z f = obstruction D.z g := by
  apply sub_eq_zero.mp
  unfold obstruction
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨_,hf.comp₂ hg (fun a b => D.z (a*b⁻¹)),D.same u he he'⟩

noncomputable def sec (a : Q) : P := by
  classical
  exact if a = 1 then 1 else (D.onto a).choose

@[simp] theorem sec_one : D.sec 1 = 1 := by simp [sec]

@[simp] theorem sec_spec (a : Q) : D.π (D.sec a) = a := by
  unfold sec
  split
  · subst a; exact map_one _
  · exact (D.onto a).choose_spec

noncomputable def factor (u : Γ →* Q) (a b : Γ) : ZMod p :=
  D.z (err (D.sec ∘ u) a b)

theorem factor_cocycle (u : Γ →* Q) : Cocycle (D.factor u) := by
  refine ⟨fun g => by simp [factor,err,D.zero],fun g => by simp [factor,err,D.zero],?_⟩
  intro a b c
  let f := D.sec ∘ u
  have h := D.err_ker u (f := f) (fun x => D.sec_spec _)
  unfold factor
  rw [← D.add _ _ (h _ _) (h _ _),← D.add _ _ (h _ _) (h _ _)]
  congr 1
  change err f a b * err f (a*b) c = err f b c * (f a * f (b*c) * (f (a*(b*c)))⁻¹)
  rw [← mul_assoc,← mul_assoc,D.central _ _ (h b c)]
  unfold err
  rw [mul_assoc a b c]
  group

end Layer
end PrimeLift

/- # A bounded-degree arithmetic criterion over finite Galois fields -/

namespace PrimeLift
open NumberField IntermediateField
open scoped ComplexConjugate

theorem absolute_conjugation (e : Omega →+* ℂ) :
    ∃ c : Absolute, ∀ x, e (c x) = conj (e x) := by
  let v := (starRingEnd ℂ).comp e
  apply point_transitive lc_omega e v
  intro x h
  have hx : x ∈ (⊥ : FieldPart) := by
    rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
    exact fun g _ => h g
  obtain ⟨r,rfl⟩ := mem_bot.mp hx
  simp

def Compatible (E : FieldPart) (z : Omega) (e : Omega →+* ℂ) : Prop :=
  conj (e z) = e z → ∀ a : E, conj (e a) = e a

variable {p : ℕ} {P Q : Type} [Group P] [Group Q]

noncomputable def Layer.classOf (D : Layer p P Q) (u : Absolute →* Q) : Defect p Absolute :=
  obstruction D.z (D.sec ∘ u)

/-- A bounded-degree primitive form of the arithmetic finiteness statement. -/
def BoundedFields (D : Layer p P Q) (d : ℕ) (z : Omega) (e : Omega →+* ℂ) : Prop :=
  ∃ S : Set (Defect p Absolute), S.Finite ∧
    ∀ (E : FieldPart) [IsGalois ℚ E] [FiniteDimensional ℚ E]
      (U : Gal(E/ℚ) →* Q),
      Nat.card Gal(E/ℚ) ≤ d → z ∈ E → Compatible E z e → GoodReduction E D U →
      D.classOf (U.comp (restrict E)) ∈ S

def FiniteArithmetic (p : ℕ) : Prop :=
  ∀ (P Q : Type) [Group P] [Group Q] [Finite P] [Finite Q],
    ∀ (D : Layer p P Q) (d : ℕ) (z : Omega) (e : Omega →+* ℂ),
      IsPrimitiveRoot z p → BoundedFields D d z e

theorem finite_defects [hp : Fact p.Prime] (h : FiniteArithmetic p) : FiniteDefects (places p) p := by
  intro P Q _ _ _ _ _ hQ k hex D
  obtain ⟨z,hz⟩ := exists_cyclotomic_generator ⟨p,hp.out⟩
  let e := (IsAlgClosed.lift (R := ℚ) : Omega →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c,hc⟩ := absolute_conjugation e
  obtain ⟨S,hS,he⟩ := h P Q D (Nat.card Q * p^k * (p-1)) z e hz
  refine ⟨c,S,hS,?_⟩
  intro u χ f hu hχ hf ha hd hu' hχ'
  obtain ⟨E,_,_,U,hcE,hzE,hU,hg,hs⟩ := hd.field hQ hu hχ D hex hz
  have hcomp : Compatible E z e := by
    intro hre x
    have h1 := hs c hu' hχ' (e.injective ((hc z).trans hre))
    have hmem := MonoidHom.mem_ker.mpr h1
    rw [restrict,E.restrictNormalHom_ker] at hmem
    rw [← hc,(IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem _ x.property]
  have hh : U.comp (restrict E) = u := MonoidHom.ext hU
  have hclass := he E U hcE hzE hcomp hg
  rw [hh] at hclass
  rw [D.obstruction_same hf (hu.comp D.sec) u ha (fun a => D.sec_spec _)]
  exact hclass

theorem arithmetic_p_groups [Fact p.Prime] (h : FiniteArithmetic p)
    (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) : InverseGalois.IsRealizable ℚ G :=
  p_realization p (finite_defects h) G hG

end PrimeLift

/- # Restricting endomorphisms to the range of a matrix -/

namespace CrossedMatrices
open Matrix Module

variable {E I : Type} [Field E] [Fintype I] [DecidableEq I]

/-- A nonzero singular map factors through a strictly smaller free space.
Both the inclusion of its image and projection onto that image split. -/
theorem image_factors (A : Matrix I I E) (ha : A ≠ 0) (hb : ¬ IsUnit A) :
    ∃ n : ℕ, 0 < n ∧ n < Fintype.card I ∧
      ∃ (X : Matrix I (Fin n) E) (L : Matrix (Fin n) I E) (R : Matrix I (Fin n) E),
        L * X = 1 ∧ A * R = X ∧ X * L * A = A := by
  let f := Matrix.toLin' A
  let n := Module.finrank E (LinearMap.range f)
  have hp : 0 < n := by
    have hf : f ≠ 0 := fun h => ha (Matrix.toLin'.injective (h.trans (map_zero _).symm))
    exact Nat.pos_of_ne_zero fun h => hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have hn : n < Fintype.card I := by
    have hr : LinearMap.range f ≠ ⊤ := by
      intro he
      obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f he
      have h := congrArg LinearMap.toMatrix' hg
      rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at h
      have he' : A * g.toMatrix' = 1 := by simpa [f] using h
      exact hb (IsUnit.of_mul_eq_one _ he')
    simpa only [n,Module.finrank_pi] using Submodule.finrank_lt hr
  let e : LinearMap.range f ≃ₗ[E] (Fin n → E) := (Module.finBasis E _).equivFun
  let i := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let j := e.toLinearMap.comp f.rangeRestrict
  have hi : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  have hj : Function.Surjective j := e.surjective.comp (LinearMap.range_rangeRestrict f |>
    LinearMap.range_eq_top.mp)
  obtain ⟨l,hl⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨r,hr⟩ := j.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)
  have hij : i.comp j = f := by
    apply LinearMap.ext; intro x
    change ((e.symm (e (f.rangeRestrict x))).val) = _
    rw [e.symm_apply_apply]
    rfl
  have hm : i.toMatrix' * j.toMatrix' = A := by
    rw [← LinearMap.toMatrix'_comp,hij]
    simp [f]
  refine ⟨n,hp,hn,i.toMatrix',l.toMatrix',r.toMatrix',?_,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id]
  · rw [← hm,Matrix.mul_assoc,← LinearMap.toMatrix'_comp,hr,LinearMap.toMatrix'_id,Matrix.mul_one]
  · rw [← hm,← Matrix.mul_assoc,Matrix.mul_assoc _ l.toMatrix' i.toMatrix',
      ← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id,Matrix.mul_one]

end CrossedMatrices

/- # Projective semilinear matrix actions with a prescribed multiplier -/

namespace CrossedMatrices
open Matrix

variable {G E I J K : Type} [Group G] [Field E] [MulSemiringAction G E]

theorem act_mul [Fintype J] (g : G) (A : Matrix I J E) (B : Matrix J K E) :
    g • (A * B) = (g • A) * (g • B) :=
  Matrix.map_mul (L := A) (M := B) (f := MulSemiringAction.toRingHom G E g)

theorem act_one [DecidableEq I] (g : G) : g • (1 : Matrix I I E) = 1 :=
  Matrix.map_one (fun x : E => g • x) (smul_zero _) (smul_one _)

theorem act_scalar (g : G) (a : E) (X : Matrix I J E) :
    g • (a • X) = (g • a) • (g • X) := by
  ext i j
  exact smul_mul' g a (X i j)

structure Multiplier (G E : Type) [Group G] [Field E] [MulSemiringAction G E] where
  val : G → G → E
  nz : ∀ g h, val g h ≠ 0
  left : ∀ g, val 1 g = 1
  right : ∀ g, val g 1 = 1
  cocycle : ∀ g h s, val g h * val (g*h) s = (g • val h s) * val g (h*s)

structure Projective (c : Multiplier G E) (I : Type) [Fintype I] [DecidableEq I] where
  T : G → Matrix I I E
  one : T 1 = 1
  mul : ∀ g h, T g * (g • T h) = c.val g h • T (g*h)

namespace Projective
variable {c : Multiplier G E} [Fintype I] [DecidableEq I] (R : Projective c I)

theorem unit (g : G) : IsUnit (R.T g) := by
  apply IsUnit.of_mul_eq_one ((c.val g g⁻¹)⁻¹ • (g • R.T g⁻¹))
  rw [Matrix.mul_smul,R.mul,mul_inv_cancel,R.one,smul_smul,inv_mul_cancel₀ (c.nz _ _),one_smul]

theorem unit_det (g : G) : IsUnit (R.T g).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (R.unit g)

@[simp] theorem mul_inv (g : G) : R.T g * (R.T g)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (R.unit_det g)

@[simp] theorem inv_mul (g : G) : (R.T g)⁻¹ * R.T g = 1 :=
  Matrix.nonsing_inv_mul _ (R.unit_det g)

def Fixed (A : Matrix I I E) : Prop := ∀ g, R.T g * (g • A) = A * R.T g

def DivisionFixed : Prop := ∀ A : Matrix I I E, R.Fixed A → A ≠ 0 → IsUnit A

theorem smaller (A : Matrix I I E) (h : R.Fixed A) (ha : A ≠ 0) (hb : ¬ IsUnit A) :
    ∃ n : ℕ, 0 < n ∧ n < Fintype.card I ∧ Nonempty (Projective c (Fin n)) := by
  obtain ⟨n,hn,hlt,X,L,Y,hL,hY,hX⟩ := image_factors A ha hb
  let T (g : G) := L * R.T g * (g • X)
  have hi (g : G) : X * T g = R.T g * (g • X) := by
    have hr : R.T g * (g • X) = A * (R.T g * (g • Y)) := by
      rw [← hY,act_mul,← Matrix.mul_assoc,h g,Matrix.mul_assoc]
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (X*L),hr,← Matrix.mul_assoc,hX]
  refine ⟨n,hn,hlt,⟨⟨T,?_,?_⟩⟩⟩
  · unfold T
    rw [R.one,Matrix.mul_one,one_smul,hL]
  · intro g f
    calc
      T g * (g • T f) = L * R.T g * (g • (X * T f)) := by
        rw [act_mul g X (T f),← Matrix.mul_assoc]
      _ = _ := by
        rw [hi,act_mul,← Matrix.mul_assoc,Matrix.mul_assoc L,R.mul,
          Matrix.mul_smul L (c.val g f),Matrix.smul_mul (c.val g f),← mul_smul]

end Projective
end CrossedMatrices

/- # A projective representation whose equivariant endomorphisms form a division algebra -/

namespace CrossedMatrices
open Matrix

variable {G E I : Type} [Group G] [Field E] [MulSemiringAction G E]
    (c : Multiplier G E)

theorem regular [Fintype I] [DecidableEq I] (e : I ≃ G) : Nonempty (Projective c I) := by
  classical
  let T (g : G) : Matrix I I E := Matrix.of fun i j =>
    if e i = g * e j then c.val g (e j) else 0
  refine ⟨⟨T,?_,?_⟩⟩
  · ext i j
    simp [T,Matrix.one_apply,c.left]
  · intro g h
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (e.symm (h * e j))]
    · simp only [T,Matrix.of_apply,Matrix.smul_apply,Equiv.apply_symm_apply,if_true,
        smul_eq_mul,mul_assoc]
      split
      · exact (mul_comm _ _).trans (c.cocycle g h (e j)).symm
      · rw [zero_mul,mul_zero]
    · intro a _ ha
      have he : e a ≠ h * e j := fun he => ha (e.eq_symm_apply.mpr he)
      simp [T,he]
    · simp

theorem minimal [Finite G] :
    ∃ n : ℕ, 0 < n ∧ n ≤ Nat.card G ∧ ∃ R : Projective c (Fin n), R.DivisionFixed := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let P (n : ℕ) := 0 < n ∧ Nonempty (Projective c (Fin n))
  have he : P (Fintype.card G) := ⟨Fintype.card_pos,regular c (Fintype.equivFin G).symm⟩
  have hx : ∃ n, P n := ⟨_,he⟩
  obtain ⟨hn,⟨R⟩⟩ := Nat.find_spec hx
  refine ⟨_,hn,by rw [Nat.card_eq_fintype_card]; exact Nat.find_min' hx he,R,?_⟩
  intro A ha hn
  by_contra hb
  obtain ⟨m,hm,hlt,hr⟩ := R.smaller A ha hn hb
  rw [Fintype.card_fin] at hlt
  exact Nat.find_min hx hlt ⟨hm,hr⟩

end CrossedMatrices

/- # Linear separation of multiplicative characters, allowing repetitions -/

namespace CrossedMatrices
open Finset
open scoped Classical

variable {I X k V : Type} [Fintype I] [Monoid X] [Field k] [AddCommGroup V] [Module k V]

theorem separate_aux (S : Submodule k V) (f : I → X →* k) (e : X →* k)
    (s : Finset I) (v : I → V)
    (hs : ∀ i, i ∉ s → f i ≠ e → v i = 0)
    (h : ∀ x : X, ∑ i, f i x • v i ∈ S) :
    ∑ i, (if f i = e then v i else 0) ∈ S := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    convert h 1 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_one,one_smul]
    split
    · rfl
    · exact (hs i (notMem_empty _) ‹_›).symm
  | @insert a s ha ih =>
    by_cases he : f a = e
    · apply ih v _ h
      intro i hi hne
      exact hs i (by simp [hi,show i ≠ a from fun h => hne (h.symm ▸ he)]) hne
    obtain ⟨y,hy⟩ : ∃ y, e y ≠ f a y := by
      by_contra! heq
      exact he (MonoidHom.ext fun x => (heq x).symm)
    let w (i : I) := (f i y - f a y) • v i
    have hw (i : I) (hi : i ∉ s) (hne : f i ≠ e) : w i = 0 := by
      by_cases heq : i = a
      · simp [w,heq]
      · simp [w,hs i (by simp [heq,hi]) hne]
    have hh (x : X) : ∑ i, f i x • w i ∈ S := by
      have hx := S.sub_mem (h (x*y)) (S.smul_mem (f a y) (h x))
      rw [Finset.smul_sum,← Finset.sum_sub_distrib] at hx
      convert hx using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold w; rw [map_mul,smul_smul,mul_sub,sub_smul,mul_comm (f i x) (f a y),smul_smul]
    have H := ih w hw hh
    have hx := S.smul_mem ((e y-f a y)⁻¹) H
    rw [Finset.smul_sum] at hx
    convert hx using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rename_i hfi
      unfold w; rw [hfi,inv_smul_smul₀ (sub_ne_zero.mpr hy)]
    · rw [smul_zero]

theorem separate (S : Submodule k V) (f : I → X →* k) (e : X →* k) (v : I → V)
    (h : ∀ x : X, ∑ i, f i x • v i ∈ S) :
    ∑ i, (if f i = e then v i else 0) ∈ S :=
  separate_aux S f e univ v (by simp) h

theorem separate_one (S : Submodule k V) (f : I → X →* k) (hf : Function.Injective f)
    (v : I → V) (h : ∀ x : X, ∑ i, f i x • v i ∈ S) (j : I) :
    v j ∈ S := by
  simpa [hf.eq_iff] using separate S f (f j) v h

end CrossedMatrices

/- # Descent action and its commutant -/

namespace CrossedMatrices
open Matrix
variable {G E I : Type} [Group G] [Field E] [MulSemiringAction G E]
    [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem trace_act (g : G) (A : Matrix I I E) : (g • A).trace = g • A.trace :=
  (AddMonoidHom.map_trace (MulSemiringAction.toRingHom G E g) A).symm

namespace Projective
variable {c : Multiplier G E} (R : Projective c I)

noncomputable def act (g : G) (A : Matrix I I E) : Matrix I I E :=
  R.T g * (g • A) * (R.T g)⁻¹

theorem act_spec (g : G) (A : Matrix I I E) :
    R.act g A * R.T g = R.T g * (g • A) := by
  rw [act,Matrix.mul_assoc,R.inv_mul,Matrix.mul_one]

theorem act_eq (g : G) (A B : Matrix I I E) :
    R.act g A = B ↔ B * R.T g = R.T g * (g • A) := by
  refine ⟨fun h => h ▸ R.act_spec g A,fun h => ?_⟩
  rw [act,← h,Matrix.mul_assoc,R.mul_inv,Matrix.mul_one]

@[simp] theorem act_id (A : Matrix I I E) : R.act 1 A = A := by
  rw [R.act_eq,R.one,one_smul,Matrix.mul_one,Matrix.one_mul]

theorem act_comp (g h : G) (A : Matrix I I E) :
    R.act (g*h) A = R.act g (R.act h A) := by
  rw [R.act_eq]
  suffices he : c.val g h • (R.act g (R.act h A) * R.T (g*h)) =
      c.val g h • (R.T (g*h) * ((g*h) • A)) by
    exact (smul_right_injective _ (c.nz g h)) he
  rw [← Matrix.mul_smul _ (c.val g h),← Matrix.smul_mul (c.val g h),
    ← R.mul,← Matrix.mul_assoc,R.act_spec,Matrix.mul_assoc,← act_mul,R.act_spec,act_mul,
    mul_smul,Matrix.mul_assoc]

theorem act_smul (g : G) (a : E) (A : Matrix I I E) :
    R.act g (a • A) = (g • a) • R.act g A := by
  rw [act,act_scalar,Matrix.mul_smul _ (g • a),Matrix.smul_mul (g • a),act]

theorem act_add (g : G) (A B : Matrix I I E) :
    R.act g (A+B) = R.act g A + R.act g B := by
  rw [act,smul_add,Matrix.mul_add,Matrix.add_mul,act,act]

theorem act_product (g : G) (A B : Matrix I I E) :
    R.act g (A*B) = R.act g A * R.act g B := by
  rw [R.act_eq,Matrix.mul_assoc,R.act_spec,← Matrix.mul_assoc,R.act_spec,act_mul,Matrix.mul_assoc]

@[simp] theorem act_unity (g : G) : R.act g 1 = 1 := by
  rw [R.act_eq,Matrix.one_mul,act_one,Matrix.mul_one]

noncomputable def entry (g : G) : Matrix I I E →+* Matrix I I E where
  toFun := R.act g
  map_zero' := by simp [act]
  map_one' := R.act_unity g
  map_add' := R.act_add g
  map_mul' := R.act_product g

theorem trace (g : G) (A : Matrix I I E) : (R.act g A).trace = g • A.trace := by
  rw [act,Matrix.trace_mul_comm,← Matrix.mul_assoc,R.inv_mul,Matrix.one_mul,trace_act]

theorem fixed_iff (A : Matrix I I E) : R.Fixed A ↔ ∀ g, R.act g A = A := by
  simp only [Fixed,R.act_eq,eq_comm]

theorem fixed_trace {A : Matrix I I E} (h : R.Fixed A) (g : G) : g • A.trace = A.trace :=
  (R.trace g A).symm.trans (congrArg Matrix.trace ((R.fixed_iff A).mp h g))

def fixedRing : Subring (Matrix I I E) where
  carrier := {A | R.Fixed A}
  zero_mem' := (R.fixed_iff _).mpr fun g => map_zero (R.entry g)
  one_mem' := (R.fixed_iff _).mpr R.act_unity
  add_mem' := fun ha hb => (R.fixed_iff _).mpr fun g => by
    rw [R.act_add,(R.fixed_iff _).mp ha,(R.fixed_iff _).mp hb]
  mul_mem' := fun ha hb => (R.fixed_iff _).mpr fun g => by
    rw [R.act_product,(R.fixed_iff _).mp ha,(R.fixed_iff _).mp hb]
  neg_mem' := fun {a} ha => (R.fixed_iff _).mpr fun g =>
    (map_neg (R.entry g) a).trans (congrArg Neg.neg ((R.fixed_iff _).mp ha g))

end Projective
end CrossedMatrices

/- # Descent by separation of distinct automorphisms -/

namespace CrossedMatrices
open Matrix
variable {G E I V : Type} [Group G] [Field E] [MulSemiringAction G E]
    [Fintype I] [DecidableEq I] [AddCommGroup V] [Module E V]

theorem action_injective [FaithfulSMul G E] :
    Function.Injective (fun g : G => (MulSemiringAction.toRingHom G E g).toMonoidHom) :=
  fun _ _ h => FaithfulSMul.eq_of_smul_eq_smul (α := E) fun a => DFunLike.congr_fun h a

theorem semilinear_span [Finite G] [FaithfulSMul G E]
    (a : G → V →+ V) (h1 : ∀ v, a 1 v = v)
    (hm : ∀ g h v, a (g*h) v = a g (a h v))
    (hs : ∀ g (x : E) v, a g (x • v) = (g • x) • a g v) :
    Submodule.span E {v | ∀ g, a g v = v} = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite _
  apply top_unique
  intro v _
  have h (x : E) : ∀ g, a g (∑ b : G, a b (x • v)) = ∑ b : G, a b (x • v) := by
    intro g
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun b => (hm g b _).symm
  rw [← h1 v]
  refine separate_one _ _ action_injective (fun g => a g v) (fun x => ?_) 1
  apply Submodule.subset_span
  simp only [hs] at h
  exact h x

omit [Fintype I] [DecidableEq I] in
theorem basis_in_span (S : Set V) (e : Module.Basis I E V)
    (h : Submodule.span E S = ⊤) : ∃ b : Module.Basis I E V, ∀ i, b i ∈ S := by
  obtain ⟨B,hB,he,hl⟩ := exists_linearIndependent E S
  let b : Module.Basis B E V := Module.Basis.mk hl (by
    rw [Subtype.range_coe,he,h])
  let l := b.indexEquiv e
  refine ⟨b.reindex l,fun i => ?_⟩
  rw [Module.Basis.coe_reindex,Function.comp_apply]
  change (Module.Basis.mk hl _ (l.symm i)) ∈ S
  rw [Module.Basis.mk_apply]
  exact hB (l.symm i).property

namespace Projective
variable {c : Multiplier G E} (R : Projective c I)

theorem span [Finite G] [FaithfulSMul G E] :
    Submodule.span E (R.fixedRing : Set (Matrix I I E)) = ⊤ := by
  have he : (R.fixedRing : Set (Matrix I I E)) = {A | ∀ g, R.act g A = A} := by
    ext A; exact R.fixed_iff A
  rw [he]
  exact semilinear_span (fun g => (R.entry g).toAddMonoidHom) R.act_id R.act_comp R.act_smul

end Projective
end CrossedMatrices

/- # Trivializing honest semilinear matrix actions -/

namespace CrossedMatrices
open Matrix
variable {G E I J : Type} [Group G] [Field E] [MulSemiringAction G E]
    [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem act_vector (g : G) (A : Matrix J I E) (v : I → E) :
    g • (A *ᵥ v) = (g • A) *ᵥ (g • v) := by
  funext j
  change (MulSemiringAction.toRingHom G E g) (∑ i, A j i * v i) = ∑ i, (g • A j i) * (g • v i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => smul_mul' g _ _

theorem descent [Finite G] [FaithfulSMul G E] (T : G → Matrix I I E)
    (ht : T 1 = 1) (hm : ∀ g h, T g * (g • T h) = T (g*h)) :
    ∃ B : Matrix I I E, IsUnit B ∧ ∀ g, T g * (g • B) = B := by
  let a (g : G) : (I → E) →+ (I → E) := {
    toFun := fun v => T g *ᵥ (g • v)
    map_zero' := by simp
    map_add' := fun v w => by rw [smul_add,Matrix.mulVec_add] }
  have h1 (v : I → E) : a 1 v = v := by change T 1 *ᵥ (1 • v) = _; rw [ht,one_smul,one_mulVec]
  have hh (g h : G) (v : I → E) : a (g*h) v = a g (a h v) := by
    change T (g*h) *ᵥ ((g*h) • v) = T g *ᵥ (g • (T h *ᵥ (h • v)))
    rw [act_vector,Matrix.mulVec_mulVec,hm,mul_smul]
  have hs (g : G) (x : E) (v : I → E) : a g (x • v) = (g • x) • a g v := by
    have he : g • (x • v) = (g • x) • (g • v) := funext fun i => smul_mul' g x (v i)
    change T g *ᵥ (g • (x • v)) = (g • x) • (T g *ᵥ (g • v))
    rw [he,Matrix.mulVec_smul _ (g • x)]
  obtain ⟨b,hb⟩ := basis_in_span _ (Pi.basisFun E I) (semilinear_span a h1 hh hs)
  let B : Matrix I I E := Matrix.of fun i j => b j i
  refine ⟨B,Matrix.linearIndependent_cols_iff_isUnit.mp b.linearIndependent,fun g => ?_⟩
  ext i j
  exact congrFun (hb j g) i

end CrossedMatrices

/- # Frames for projective actions that split on a subgroup -/

namespace CrossedMatrices
open Matrix
variable {G E I : Type} [Group G] [Field E] [MulSemiringAction G E]
    [Fintype I] [DecidableEq I]

abbrev Frame (I E : Type) [Fintype I] [DecidableEq I] [Field E] := (Matrix I I E)ˣ

noncomputable def chart (B : Frame I E) : Matrix I I E ≃+* Matrix I I E :=
  { toFun := fun X => (B⁻¹).val * X * B.val
    invFun := fun X => B.val * X * (B⁻¹).val
    left_inv := fun X => by simp [← mul_assoc]
    right_inv := fun X => by simp [← mul_assoc]
    map_mul' := fun X Y => by simp [← mul_assoc]
    map_add' := fun X Y => by rw [mul_add,add_mul] }

theorem chart_apply (B : Frame I E) (X : Matrix I I E) :
    chart B X = (B⁻¹).val * X * B.val := rfl

theorem chart_spec (B : Frame I E) (X : Matrix I I E) :
    B.val * chart B X = X * B.val := by simp [chart_apply,← mul_assoc]

theorem chart_smul (B : Frame I E) (x : E) (X : Matrix I I E) :
    chart B (x • X) = x • chart B X := by
  rw [chart_apply,Matrix.mul_smul,Matrix.smul_mul,chart_apply]

theorem chart_trace (B : Frame I E) (X : Matrix I I E) :
    (chart B X).trace = X.trace := by
  rw [chart_apply,Matrix.trace_mul_comm,← Matrix.mul_assoc,Units.mul_inv,one_mul]

namespace Projective
variable {c : Multiplier G E} (R : Projective c I)

def TrivialAt (D : Subgroup G) : Prop :=
  ∃ B : Frame I E, ∀ (g : G), g ∈ D → ∀ X, chart B (R.act g X) = g • chart B X

theorem trivialize [Finite G] [FaithfulSMul G E] (D : Subgroup G)
    (u : D → E) (h1 : u 1 = 1)
    (hm : ∀ g h, u g * ((g : G) • u h) * c.val g h = u (g*h)) :
    R.TrivialAt D := by
  let T (g : D) := u g • R.T g
  have ht : T 1 = 1 := by simp [T,h1,R.one]
  have hp (g h : D) : T g * (g • T h) = T (g*h) := by
    change (u g • R.T g) * ((g : G) • (u h • R.T h)) = u (g*h) • R.T ((g : G)*h)
    rw [act_scalar,Matrix.smul_mul,Matrix.mul_smul,R.mul,smul_smul,smul_smul,hm]
  obtain ⟨B,hB,hT⟩ := descent T ht hp
  let b : Frame I E := hB.unit
  refine ⟨b,fun g hg X => ?_⟩
  have he : u ⟨g,hg⟩ • (R.T g * (g • (b : Matrix I I E))) = b.val := by
    rw [← Matrix.smul_mul]; exact hT ⟨g,hg⟩
  apply b.isUnit.mul_right_inj.mp
  rw [chart_spec]
  calc
    R.act g X * b.val = R.act g X * (u ⟨g,hg⟩ • (R.T g * (g • (b : Matrix I I E)))) := by rw [he]
    _ = _ := by
      rw [Matrix.mul_smul,← mul_assoc,R.act_spec,mul_assoc,← act_mul,← chart_spec,
        act_mul,← mul_assoc,← Matrix.smul_mul,he]

end Projective
end CrossedMatrices

/- # Matrix actions attached to scalar obstructions -/

namespace PrimeLift.Layer
open CrossedMatrices
variable {G E P Q I : Type} [Group G] [Field E] [MulSemiringAction G E] [Group P] [Group Q]
    [Fintype I] [DecidableEq I] {p : ℕ} [hp : Fact p.Prime] {z : E}

theorem pow_add (hz : IsPrimitiveRoot z p) (a b : ZMod p) :
    z ^ (a+b).val = z ^ a.val * z ^ b.val := by
  let u := Units.mk0 z (hz.ne_zero hp.out.ne_zero)
  have hu : u ^ p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz.pow_eq_one)
  simpa [u] using congrArg Units.val (GaloisLift.valpow_add hu a b)

variable (L : Layer p P Q) (U : G →* Q) (hz : IsPrimitiveRoot z p)
    (hs : ∀ g : G, g • z = z)

include hz hs

noncomputable def multiplier (hz : IsPrimitiveRoot z p) (hs : ∀ g : G, g • z = z) : Multiplier G E where
  val g h := z ^ (L.factor U g h).val
  nz _ _ := pow_ne_zero _ (hz.ne_zero hp.out.ne_zero)
  left g := by simp [(L.factor_cocycle U).1 g]
  right g := by simp [(L.factor_cocycle U).2.1 g]
  cocycle g h t := by
    rw [smul_pow',hs,← pow_add hz,← pow_add hz,(L.factor_cocycle U).2.2]

theorem split_subgroup [Finite G] [FaithfulSMul G E]
    (R : Projective (L.multiplier U hz hs) I) (D : Subgroup G) (l : D →* P)
    (hl : ∀ g : D, L.π (l g) = U g) : R.TrivialAt D := by
  let a (g : D) := L.z (l g * (L.sec (U g))⁻¹)
  have ha : a 1 = 0 := by simp [a,L.zero]
  have he (g h : D) : a g + a h + L.factor U g h = a (g*h) := by
    have hm := L.same (U.comp D.subtype) (f := l) (g := L.sec ∘ U ∘ D.subtype)
      hl (fun _ => L.sec_spec _) g h
    have hf : err l g h = 1 := by rw [err,map_mul,mul_inv_cancel]
    rw [hf,L.zero] at hm
    change 0 - L.factor U g h = a g + a h - a (g*h) at hm
    linear_combination (norm := abel) -hm
  refine R.trivialize D (fun g => z ^ (a g).val) (by simp [ha]) ?_
  intro g h
  change _ * _ * z ^ (L.factor U g h).val = _
  rw [smul_pow',hs,← pow_add hz,← pow_add hz,he]

end PrimeLift.Layer

/- # Separating integral trace equations at one residue character -/

namespace CrossedMatrices
open Finset
open scoped Classical
variable {A E k I : Type} [CommRing A] [Field E] [Field k] [Fintype I]

/-- Cancel every unwanted term while retaining a common nonzero reduction for the weights
on the desired fiber. This uses no division by a difference of conjugates. -/
theorem filter_trace (S : Subring E) (ι : A →+* E) (hi : ∀ a, ι a ∈ S)
    (v : A →+* k) (f : I → A →+* A) (J : Finset I)
    (hJ : ∀ i, i ∈ J ↔ ∀ a, v (f i a) = v a) (hn : (J.card : k) ≠ 0)
    (x : I → E) (y : E) (hx : ∀ i ∈ J, x i = y) (r : A) (hr : v r ≠ 0)
    (h : ∀ a, ∑ i, ι (f i (a*r)) * x i ∈ S) :
    ∃ d : A, v d ≠ 0 ∧ ι d * y ∈ S := by
  suffices H : ∀ (s : Finset I) (c : I → A) (b : k), b ≠ 0 →
      (∀ i ∈ J, v (c i) = b) → (∀ i ∉ s, i ∉ J → c i = 0) →
      (∀ a, ∑ i, ι (f i a * c i) * x i ∈ S) →
      ∃ d : A, v d ≠ 0 ∧ ι d * y ∈ S by
    refine H univ (fun i => f i r) (v r) hr (fun i hj => (hJ i).mp hj r) (by simp) ?_
    simpa only [map_mul] using h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c b hb hc hz ht
    refine ⟨∑ i ∈ J, c i,?_,?_⟩
    · rw [map_sum,sum_congr rfl hc,sum_const,nsmul_eq_mul]
      exact mul_ne_zero hn hb
    · specialize ht 1
      simp only [map_one,one_mul] at ht
      rw [map_sum,Finset.sum_mul]
      convert ht using 1
      rw [← sum_subset (subset_univ J) (f := fun i => ι (c i) * x i)
        (fun i _ hj => by rw [hz i (notMem_empty _) hj,map_zero,zero_mul])]
      exact sum_congr rfl fun i hj => by rw [hx i hj]
  | @insert j s _ ih =>
    intro c b hb hc hz ht
    by_cases hj : j ∈ J
    · refine ih c b hb hc (fun i hi he => hz i ?_ he) ht
      simp [hi,show i ≠ j from fun h' => he (h'.symm ▸ hj)]
    obtain ⟨t,htj⟩ := not_forall.mp (mt (hJ j).mpr hj)
    let d (i : I) := (f i t - f j t) * c i
    refine ih d ((v t - v (f j t)) * b) (mul_ne_zero (sub_ne_zero.mpr (Ne.symm htj)) hb) ?_ ?_ ?_
    · intro i hi
      simp only [d,map_mul,map_sub,(hJ i).mp hi,hc i hi]
    · intro i hi he
      by_cases hij : i = j
      · simp [d,hij]
      · simp [d,hz i (by simp [hij,hi]) he]
    · intro a
      have h' := S.sub_mem (ht (a*t)) (S.mul_mem (hi (f j t)) (ht a))
      rw [Finset.mul_sum,← sum_sub_distrib] at h'
      convert h' using 1
      exact sum_congr rfl fun i _ => by simp only [d,map_mul,map_sub]; ring

end CrossedMatrices

/- # Local integrality at the finite places of a number field -/

namespace CrossedMatrices
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E]

abbrev Place (E : Type) [Field E] := HeightOneSpectrum (𝓞 E)
noncomputable abbrev embed (E : Type) [Field E] := algebraMap (𝓞 E) E
noncomputable abbrev whole (E : Type) [Field E] := (embed E).range

noncomputable def localRing (v : Place E) : Subring E :=
  ((v.valuation E).valuationSubring).toSubring

theorem local_iff (v : Place E) (x : E) :
    x ∈ localRing v ↔ v.valuation E x ≤ 1 := Iff.rfl

theorem local_embed (v : Place E) (a : 𝓞 E) : embed E a ∈ localRing v :=
  v.valuation_le_one a

theorem whole_le (v : Place E) : whole E ≤ localRing v := by
  rintro x ⟨a,rfl⟩; exact local_embed v a

theorem local_global (x : E) : x ∈ whole E ↔ ∀ v : Place E, x ∈ localRing v :=
  ⟨fun h v => whole_le v h, HeightOneSpectrum.mem_integers_of_valuation_le_one E x⟩

theorem local_finite (x : E) : {v : Place E | x ∉ localRing v}.Finite := by
  simp only [local_iff,not_le]
  exact HeightOneSpectrum.Support.finite _ x

theorem local_clear {v : Place E} {x : E} (hx : x ∈ localRing v) :
    ∃ a : 𝓞 E, a ∉ v.asIdeal ∧ embed E a * x ∈ whole E := by
  obtain ⟨n,d,hd⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  exact ⟨d,d.property,n,hd.symm.trans (mul_comm _ _)⟩

theorem local_cancel {v : Place E} {a : 𝓞 E} {x : E} (ha : a ∉ v.asIdeal)
    (h : embed E a * x ∈ localRing v) : x ∈ localRing v := by
  rw [local_iff,map_mul,v.valuation_eq_one_iff_notMem.mpr ha,one_mul] at h
  exact h

theorem local_or_inv (v : Place E) (x : E) : x ∈ localRing v ∨ x⁻¹ ∈ localRing v := by
  rcases le_total (v.valuation E x) 1 with h|h
  · exact Or.inl h
  · right
    rw [local_iff,map_inv₀]
    exact inv_le_one_of_one_le₀ h

theorem local_of_integral (v : Place E) {x : E} (h : IsIntegral ℤ x) : x ∈ localRing v :=
  local_embed v ⟨x,h⟩

theorem smul_embed (g : Gal(E/ℚ)) (a : 𝓞 E) : embed E (g • a) = g • embed E a := rfl

noncomputable def pull (v : Place E) (g : Gal(E/ℚ)) : Place E := by
  let f := MulSemiringAction.toRingEquiv Gal(E/ℚ) (𝓞 E) g
  refine ⟨v.asIdeal.comap f,Ideal.comap_isPrime _ _,?_⟩
  intro h
  apply v.ne_bot
  rw [← Ideal.map_comap_of_surjective f f.surjective v.asIdeal,h,Ideal.map_bot]

theorem pull_mem (v : Place E) (g : Gal(E/ℚ)) (a : 𝓞 E) :
    a ∈ (pull v g).asIdeal ↔ g • a ∈ v.asIdeal := Iff.rfl

@[simp] theorem pull_one (v : Place E) : pull v 1 = v := by
  apply HeightOneSpectrum.ext
  ext a; rw [pull_mem,one_smul]

theorem pull_mul (v : Place E) (g h : Gal(E/ℚ)) : pull v (g*h) = pull (pull v g) h := by
  apply HeightOneSpectrum.ext
  ext a; rw [pull_mem,pull_mem,pull_mem,mul_smul]

theorem local_pull_aux {v : Place E} {g : Gal(E/ℚ)} {x : E}
    (hx : x ∈ localRing (pull v g)) : g • x ∈ localRing v := by
  obtain ⟨d,hd,r,hr⟩ := local_clear hx
  apply local_cancel (a := g • d) hd
  rw [smul_embed,← smul_mul',← hr,← smul_embed]
  exact local_embed _ _

theorem local_pull (v : Place E) (g : Gal(E/ℚ)) (x : E) :
    g • x ∈ localRing v ↔ x ∈ localRing (pull v g) := by
  refine ⟨fun h => ?_,local_pull_aux⟩
  rw [← inv_smul_smul g x]
  apply local_pull_aux
  rw [← pull_mul,mul_inv_cancel,pull_one]
  exact h

end CrossedMatrices

/- # A fixed element of an invariant ideal outside a given prime -/

namespace CrossedMatrices
open Finset

theorem nonvanishing_fixed {A G : Type} [CommRing A] [Group G] [Fintype G]
    [MulSemiringAction G A] (J : Ideal A) (hJ : ∀ g : G, ∀ x ∈ J, g • x ∈ J)
    (P : Ideal A) [hp : P.IsMaximal] {x : A} (hx : x ∈ J) (hn : x ∉ P) :
    ∃ b ∈ J, b ∉ P ∧ ∀ g : G, g • b = b := by
  classical
  obtain ⟨a,i,hi,he⟩ := hp.exists_inv hn
  let w := 1 - a*x
  have hw : w ∈ P := by rw [show w = i by unfold w; rw [sub_eq_iff_eq_add,add_comm,he]]; exact hi
  let y := ∏ g : G, g • w
  have hy : y ∈ P := by
    have he : y = (1 : G) • w * ∏ g ∈ (univ.erase (1 : G)), g • w :=
      (mul_prod_erase _ _ (mem_univ _)).symm
    rw [he,one_smul]
    exact P.mul_mem_right _ hw
  refine ⟨1-y,?_,fun h => hp.ne_top ((Ideal.eq_top_iff_one P).mpr ?_),?_⟩
  · have hm (s : Finset G) : 1 - ∏ g ∈ s, g • w ∈ J := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert g s hg ih =>
        rw [prod_insert hg]
        have h : 1 - g • w ∈ J := by
          rw [show w = 1-a*x from rfl,smul_sub,smul_one,sub_sub_cancel]
          exact hJ _ _ (J.mul_mem_left a hx)
        rw [show 1 - g • w * ∏ j ∈ s, j • w =
          1 - g • w + g • w * (1 - ∏ j ∈ s, j • w) by ring]
        exact J.add_mem h (J.mul_mem_left _ ih)
    exact hm univ
  · simpa using P.add_mem h hy
  · intro g
    rw [smul_sub,smul_one]
    congr 1
    change (MulSemiringAction.toRingHom G A g) (∏ j : G, j • w) = y
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun j => (mul_smul g j w).symm

end CrossedMatrices

/- # Integral trace duals in a finite Galois field -/

namespace CrossedMatrices
open NumberField
variable {E : Type} [Field E] [NumberField E]

noncomputable def fieldSum : E →+ E where
  toFun := fun x => ∑ g : Gal(E/ℚ), g • x
  map_zero' := by simp
  map_add' := by simp [smul_add,Finset.sum_add_distrib]

theorem fieldSum_formula (x : E) : fieldSum x = ∑ g : Gal(E/ℚ), g • x := rfl

theorem fieldSum_eq [IsGalois ℚ E] (x : E) :
    fieldSum x = algebraMap ℚ E (Algebra.trace ℚ E x) :=
  (trace_eq_sum_automorphisms (K := ℚ) x).symm

theorem fieldSum_act (g : Gal(E/ℚ)) (x : E) : fieldSum (g • x) = fieldSum x :=
  Fintype.sum_equiv (Equiv.mulRight g) (fun f => f • (g • x)) (fun f => f • x)
    fun f => (mul_smul f g x).symm

theorem fieldSum_fixed {x : E} (h : ∀ g : Gal(E/ℚ), g • x = x) :
    fieldSum x = Fintype.card Gal(E/ℚ) * x := by
  rw [fieldSum_formula]; simp [h]

def TraceIntegral (x : E) : Prop :=
  ∀ a : 𝓞 E, fieldSum (embed E a * x) ∈ whole E

variable {x y : E}
theorem TraceIntegral.add (hx : TraceIntegral x) (hy : TraceIntegral y) :
    TraceIntegral (x+y) := fun a => by
  rw [mul_add,map_add]; exact (whole E).add_mem (hx _) (hy _)

theorem TraceIntegral.scale (hx : TraceIntegral x) (a : 𝓞 E) :
    TraceIntegral (embed E a * x) := fun b => by rw [← mul_assoc,← map_mul]; exact hx _

theorem TraceIntegral.act (hx : TraceIntegral x) (g : Gal(E/ℚ)) :
    TraceIntegral (g • x) := fun a => by
  rw [← fieldSum_act g⁻¹,smul_mul',inv_smul_smul,← smul_embed]
  exact hx _

noncomputable def numeratorIdeal (x : E) : Ideal (𝓞 E) where
  carrier := {a | TraceIntegral (embed E a * x)}
  zero_mem' := by
    change TraceIntegral _
    intro b
    simp
  add_mem' := fun {a b} ha hb => by
    change TraceIntegral _
    rw [map_add,add_mul]
    exact TraceIntegral.add ha hb
  smul_mem' := fun a b hb => by
    change TraceIntegral (embed E (a*b) * x)
    rw [map_mul,mul_assoc]
    exact TraceIntegral.scale hb _

theorem numerator_stable (hx : ∀ g : Gal(E/ℚ), g • x = x)
    (g : Gal(E/ℚ)) (a : 𝓞 E) (ha : a ∈ numeratorIdeal x) : g • a ∈ numeratorIdeal x := by
  change TraceIntegral (embed E a * x) at ha
  have he := ha.act g
  rw [smul_mul',← smul_embed,hx] at he
  exact he

theorem no_large_pole (v : Place E) (q : ℕ) (hq : q ≠ 0) (hp : (q : 𝓞 E) ∈ v.asIdeal)
    (a : 𝓞 E) (ha : a ∉ v.asIdeal) :
    ¬ TraceIntegral (embed E a * ((q : E) * Fintype.card Gal(E/ℚ))⁻¹) := by
  let m := (q : E) * Fintype.card Gal(E/ℚ)
  intro ht
  have hn (g : Gal(E/ℚ)) : g • m⁻¹ = m⁻¹ := by
    change g m⁻¹ = _
    simp [m]
  obtain ⟨b,hb,ho,hf⟩ := nonvanishing_fixed (numeratorIdeal m⁻¹) (numerator_stable hn)
    v.asIdeal (x := a) ht ha
  change TraceIntegral (embed E b * m⁻¹) at hb
  have h := hb 1
  rw [map_one,one_mul,fieldSum_fixed (fun g => by rw [smul_mul',← smul_embed,hf,hn])] at h
  obtain ⟨d,hd⟩ := h
  apply ho
  have he : b = q * d := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_mul,map_natCast,hd]
    have h1 : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have h2 : (Fintype.card Gal(E/ℚ) : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold m
    field_simp
  rw [he]
  exact v.asIdeal.mul_mem_right _ hp

end CrossedMatrices

/- # Bounds for the trace dual at small and large primes -/

namespace CrossedMatrices
open NumberField Finset
variable {E : Type} [Field E] [NumberField E]

def inertial (v : Place E) (g : Gal(E/ℚ)) : Prop :=
  ∀ a : 𝓞 E, g • a - a ∈ v.asIdeal

theorem inertial_iff {k : Type} [Field k] {v : Place E} {f : 𝓞 E →+* k}
    (hf : RingHom.ker f = v.asIdeal) (g : Gal(E/ℚ)) :
    inertial v g ↔ ∀ a : 𝓞 E, f (g • a) = f a := by
  unfold inertial
  simp only [← hf,RingHom.mem_ker,map_sub,sub_eq_zero]

theorem bound_small (v : Place E) (q : ℕ) (hq : q ≠ 0) (hp : (q : 𝓞 E) ∈ v.asIdeal)
    (a : 𝓞 E) (ha : a ∉ v.asIdeal) (x : E) (ht : TraceIntegral (embed E a * x)) :
    ((q : E) * Fintype.card Gal(E/ℚ)) * x ∈ localRing v := by
  let m := (q : E) * Fintype.card Gal(E/ℚ)
  by_cases h : m * x ∈ localRing v
  · exact h
  have hx : x ≠ 0 := fun e => h (by rw [e,mul_zero]; exact (localRing v).zero_mem)
  obtain ⟨d,hd,c,hc⟩ := local_clear ((local_or_inv v (m*x)).resolve_left h)
  have he : embed E c * (embed E a * x) = embed E (d*a) * m⁻¹ := by
    rw [hc,map_mul,mul_inv_rev]
    field_simp
  have hy := ht.scale c
  rw [he] at hy
  exact (no_large_pole v q hq hp (d*a) (v.asIdeal.primeCompl.mul_mem hd ha) hy).elim

theorem bound_large (v : Place E) (q : ℕ) (hq : Fintype.card Gal(E/ℚ) < q)
    {k : Type} [Field k] [CharP k q] (f : 𝓞 E →+* k) (hf : RingHom.ker f = v.asIdeal)
    (a : 𝓞 E) (ha : a ∉ v.asIdeal) (x : E) (ht : TraceIntegral (embed E a * x))
    (hx : ∀ g : Gal(E/ℚ), inertial v g → g • x = x) :
    x ∈ localRing v := by
  classical
  let J := (univ : Finset Gal(E/ℚ)).filter (inertial v)
  have hJ (g : Gal(E/ℚ)) : g ∈ J ↔ ∀ a : 𝓞 E, f (g • a) = f a := by
    simp only [J,mem_filter,mem_univ,true_and,inertial_iff hf]
  have hn : (J.card : k) ≠ 0 := by
    have hp : 0 < J.card := card_pos.mpr ⟨1,(hJ 1).mpr fun a => by rw [one_smul]⟩
    intro h
    exact (lt_of_le_of_lt (card_le_univ J) hq).not_ge
      (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff k q J.card).mp h))
  have h (b : 𝓞 E) :
      ∑ g : Gal(E/ℚ), embed E (g • (b*a)) * (g • x) ∈ whole E := by
    simp only [smul_embed,← smul_mul']
    rw [← fieldSum_formula,map_mul (embed E),mul_assoc]
    exact ht b
  have hnf : f a ≠ 0 := fun he => ha (hf ▸ (show a ∈ RingHom.ker f from he))
  obtain ⟨d,hd,hx'⟩ := filter_trace (whole E) (embed E) (fun r => ⟨r,rfl⟩) f
    (MulSemiringAction.toRingHom Gal(E/ℚ) (𝓞 E)) J hJ hn (fun g => g • x) x
    (fun g hg => hx g (mem_filter.mp hg).2) a hnf h
  exact local_cancel (a := d) (by rw [← hf]; exact hd) (whole_le v hx')

end CrossedMatrices

/- # Residue fields and the finite exceptional set -/

namespace CrossedMatrices
open NumberField PrimeLift
variable {E : Type} [Field E] [NumberField E]

theorem place_residue (v : Place E) :
    ∃ (q : Nat.Primes) (f : 𝓞 E →+* Residue q), RingHom.ker f = v.asIdeal := by
  let k := (𝓞 E) ⧸ v.asIdeal
  let : Field k := Ideal.Quotient.field _
  let : Finite k := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let q : Nat.Primes := ⟨ringChar k,CharP.char_is_prime k _⟩
  let : Fact q.val.Prime := ⟨q.property⟩
  let : CharP k q.val := inferInstanceAs (CharP k (ringChar k))
  let : Algebra (ZMod q.val) k := ZMod.algebra k q.val
  let e := (IsAlgClosed.lift (R := ZMod q.val) : k →ₐ[ZMod q.val] Residue q).toRingHom
  refine ⟨q,e.comp (Ideal.Quotient.mk _),?_⟩
  ext a
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff e e.injective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem finite_primes (x : 𝓞 E) (hx : x ≠ 0) :
    {v : Place E | x ∈ v.asIdeal}.Finite := by
  refine (local_finite (embed E x)⁻¹).subset ?_
  intro v hv h
  have hx0 : embed E x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx
  have h1 := v.valuation_lt_one_iff_mem (K := E) x |>.mpr hv
  have h2 := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 ((local_iff _ _).mp h)
    zero_le zero_lt_one
  rw [← map_mul,mul_inv_cancel₀ hx0,map_one,one_mul] at h2
  exact lt_irrefl _ h2

def Unramified (v : Place E) : Prop := ∀ g : Gal(E/ℚ), inertial v g → g = 1

theorem finite_ramified (E : Type) [Field E] [NumberField E] :
    {v : Place E | ¬ Unramified v}.Finite := by
  have h (g : Gal(E/ℚ)) (hg : g ≠ 1) :
      {v : Place E | inertial v g}.Finite := by
    have h' : ∃ x : 𝓞 E, g • x ≠ x := by
      by_contra! hf
      apply hg
      have hh (x : 𝓞 E) : g (embed E x) = embed E x := congrArg (embed E) (hf x)
      ext x
      obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
      rw [map_div₀,hh,hh]; rfl
    obtain ⟨x,hx⟩ := h'
    exact (finite_primes (g • x-x) (sub_ne_zero.mpr hx)).subset fun v hv => hv x
  refine ((Set.toFinite {g : Gal(E/ℚ) | g ≠ 1}).biUnion h).subset ?_
  intro v hv
  change ¬ ∀ g : Gal(E/ℚ), inertial v g → g = 1 at hv
  push Not at hv
  obtain ⟨g,hi,hg⟩ := hv
  exact Set.mem_iUnion₂.mpr ⟨g,hg,hi⟩

end CrossedMatrices

/- # Matrix orders over local rings -/

namespace CrossedMatrices
open Matrix NumberField
variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]

noncomputable def matrixRing (v : Place E) : Subring (Matrix I I E) where
  carrier := {X | ∀ i j, X i j ∈ localRing v}
  zero_mem' := fun i j => (localRing v).zero_mem
  one_mem' := fun i j => by rw [Matrix.one_apply]; split <;> simp
  add_mem' := fun ha hb i j => (localRing v).add_mem (ha i j) (hb i j)
  neg_mem' := fun ha i j => (localRing v).neg_mem (ha i j)
  mul_mem' := fun {A B} ha hb i j => by
    rw [Matrix.mul_apply]
    exact (localRing v).sum_mem fun k _ => (localRing v).mul_mem (ha i k) (hb k j)

theorem matrix_mem (v : Place E) (A : Matrix I I E) :
    A ∈ matrixRing v ↔ ∀ i j, A i j ∈ localRing v := Iff.rfl

theorem matrix_smul {v : Place E} {A : Matrix I I E} {a : E} (ha : a ∈ localRing v)
    (h : A ∈ matrixRing v) : a • A ∈ matrixRing v :=
  fun i j => (localRing v).mul_mem ha (h i j)

theorem matrix_trace {v : Place E} {A : Matrix I I E} (h : A ∈ matrixRing v) :
    A.trace ∈ localRing v := (localRing v).sum_mem fun i _ => h i i

theorem matrix_pull (v : Place E) (g : Gal(E/ℚ)) (A : Matrix I I E) :
    g • A ∈ matrixRing v ↔ A ∈ matrixRing (pull v g) := by
  simp only [matrix_mem,Matrix.smul_apply,local_pull]

theorem matrix_finite (A : Matrix I I E) : {v : Place E | A ∉ matrixRing v}.Finite := by
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j => local_finite (A i j)).subset ?_
  intro v hv
  rw [Set.mem_iUnion]
  rw [Set.mem_ofPred_eq,matrix_mem] at hv
  push Not at hv
  obtain ⟨i,j,h⟩ := hv
  exact ⟨i,Set.mem_iUnion.mpr ⟨j,h⟩⟩

omit [NumberField E] in
@[simp] theorem chart_one (A : Matrix I I E) : chart 1 A = A := by simp [chart_apply]

noncomputable def framed (v : Place E) (B : Frame I E) : Subring (Matrix I I E) :=
  (matrixRing v).comap (chart B).toRingHom

theorem framed_mem (v : Place E) (B : Frame I E) (A : Matrix I I E) :
    A ∈ framed v B ↔ chart B A ∈ matrixRing v := Iff.rfl

theorem framed_smul {v : Place E} {B : Frame I E} {A : Matrix I I E} {a : E}
    (ha : a ∈ localRing v) (h : A ∈ framed v B) : a • A ∈ framed v B := by
  rw [framed_mem,chart_smul]
  exact matrix_smul ha h

theorem framed_trace {v : Place E} {B : Frame I E} {A : Matrix I I E}
    (h : A ∈ framed v B) : A.trace ∈ localRing v := by
  rw [← chart_trace B]; exact matrix_trace h

end CrossedMatrices

/- # An integral generating frame selected by a maximal determinant -/

namespace CrossedMatrices
open Matrix NumberField
variable {E I J : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I] [Finite J]

theorem frame_max (v : Place E) (u : J → I → E) (e : I → J)
    (he : Matrix.of (fun i j => u (e j) i) = (1 : Matrix I I E)) :
    ∃ (B : Frame I E) (a : I → J), (∀ i j, B.val i j = u (a j) i) ∧
      ∀ j i, ((B⁻¹).val *ᵥ u j) i ∈ localRing v := by
  classical
  let : Fintype J := Fintype.ofFinite _
  let M (b : I → J) : Matrix I I E := Matrix.of fun i j => u (b j) i
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun b => v.valuation E (M b).det) ⟨e,Finset.mem_univ e⟩
  have hpos : 0 < v.valuation E (M a).det := by
    apply lt_of_lt_of_le _ (ha e (Finset.mem_univ e))
    rw [show M e = 1 from he,det_one,map_one]
    exact zero_lt_one
  have hu : IsUnit (M a).det := isUnit_iff_ne_zero.mpr fun h => by
    rw [h,map_zero] at hpos
    exact lt_irrefl _ hpos
  let B : Frame I E := ((Matrix.isUnit_iff_isUnit_det _).mpr hu).unit
  refine ⟨B,a,fun _ _ => rfl,fun j i => ?_⟩
  have hM : M (Function.update a i j) = (M a).updateCol i (u j) := by
    ext k l
    by_cases h : l = i <;> simp [M,h]
  have hm := ha (Function.update a i j) (Finset.mem_univ _)
  rw [hM,← cramer_apply,← det_smul_inv_mulVec_eq_cramer _ _ hu,
    Pi.smul_apply,smul_eq_mul,map_mul] at hm
  rw [local_iff,Matrix.coe_units_inv]
  change v.valuation E (((M a)⁻¹ *ᵥ u j) i) ≤ 1
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact hm) hpos

end CrossedMatrices

/- # Projective representations after a change of basis -/

namespace CrossedMatrices.Projective
open Matrix NumberField
variable {E G I : Type} [Field E] [Group G] [MulSemiringAction G E]
    [Fintype I] [DecidableEq I] {c : Multiplier G E} (R : Projective c I)

noncomputable def changeFrame (B : Frame I E) : Projective c I where
  T g := (B⁻¹).val * R.T g * (g • B.val)
  one := by simp [R.one]
  mul g h := by
    have he : (g • B.val) * (g • (B⁻¹).val) = 1 := by rw [← act_mul,Units.mul_inv,act_one]
    rw [act_mul,act_mul,← mul_assoc,← mul_assoc,mul_assoc _ (g • B.val),he,
      mul_one,mul_assoc _ (R.T g),R.mul,Matrix.mul_smul _ (c.val g h),
      Matrix.smul_mul (c.val g h),← mul_smul]

theorem chart_act (B : Frame I E) (g : G) (X : Matrix I I E) :
    chart B (R.act g X) = (R.changeFrame B).act g (chart B X) := by
  symm
  rw [act_eq]
  change chart B (R.act g X) * ((B⁻¹).val * R.T g * (g • B.val)) =
    (B⁻¹).val * R.T g * (g • B.val) * (g • chart B X)
  rw [← mul_assoc,← mul_assoc,chart_apply B (R.act g X),mul_assoc _ B.val,Units.mul_inv,
    mul_one,mul_assoc _ (R.act g X),R.act_spec,mul_assoc _ (g • B.val),← act_mul,
    chart_spec,act_mul,← mul_assoc,← mul_assoc]

theorem inv_formula (g : G) :
    (R.T g)⁻¹ = (c.val g g⁻¹)⁻¹ • (g • R.T g⁻¹) := by
  apply (R.unit g).mul_right_inj.mp
  rw [R.mul_inv,Matrix.mul_smul,R.mul,mul_inv_cancel,R.one,smul_smul,
    inv_mul_cancel₀ (c.nz _ _),one_smul]

theorem integral_frame [Finite G] [NumberField E] (v : Place E)
    (hc : ∀ g h, c.val g h ∈ localRing v) :
    ∃ B : Frame I E, ∀ g : G, (R.changeFrame B).T g ∈ matrixRing v := by
  let u (j : G × I) (i : I) := R.T j.1 i j.2
  obtain ⟨B,a,hB,hA⟩ := frame_max v u (fun i => (1,i)) (by ext; simp [u,R.one])
  refine ⟨B,fun g i j => ?_⟩
  let w (k : I) := (g • B.val) k j
  have he : R.T g *ᵥ w = c.val g (a j).1 • u (g*(a j).1,(a j).2) := by
    funext k
    have h1 : w = fun l => (g • R.T (a j).1) l (a j).2 := by
      ext l
      simp only [w,Matrix.smul_apply,hB,u]
    rw [h1]
    change (R.T g * (g • R.T (a j).1)) k (a j).2 = _
    rw [R.mul]; rfl
  change (((B⁻¹).val * R.T g) *ᵥ w) i ∈ localRing v
  rw [← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
  exact (localRing v).mul_mem (hc _ _) (hA _ _)

end CrossedMatrices.Projective

/- # Integral frames stable under the decomposition group -/

namespace CrossedMatrices
open NumberField
variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]

def decomposition (v : Place E) (H : Subgroup Gal(E/ℚ)) : Subgroup H where
  carrier := {g | pull v g.val = v}
  one_mem' := pull_one _
  mul_mem' := fun {g h} hg hh => by
    change pull v (g.val*h.val) = v
    rw [pull_mul,show pull v g.val = v from hg]
    exact hh
  inv_mem' := fun {g} hg => by
    have e := pull_mul v g.val g.val⁻¹
    rw [mul_inv_cancel,pull_one,show pull v g.val = v from hg] at e
    exact e.symm

theorem inertial_fixes {v : Place E} {g : Gal(E/ℚ)} (hg : inertial v g) :
    pull v g = v := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext a
  rw [pull_mem]
  constructor
  · intro h
    simpa using v.asIdeal.sub_mem h (hg a)
  · intro h
    simpa using v.asIdeal.add_mem (hg a) h

def Large (v : Place E) (d : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ d → (m : 𝓞 E) ∉ v.asIdeal

namespace Projective
variable {H : Subgroup Gal(E/ℚ)} {c : Multiplier H E} (R : Projective c I)

def Stable (v : Place E) (B : Frame I E) : Prop :=
  ∀ g : H, g ∈ decomposition v H → ∀ X ∈ framed v B, R.act g X ∈ framed v B

def Quiet (v : Place E) (B : Frame I E) : Prop :=
  ∀ g : Gal(E/ℚ), inertial v g → ∀ X, R.Fixed X → g • chart B X = chart B X

theorem stable_if (v : Place E) (B : Frame I E)
    (ht : ∀ g : H, (R.changeFrame B).T g ∈ matrixRing v)
    (hc : ∀ g h, (c.val g h)⁻¹ ∈ localRing v) : R.Stable v B := by
  intro g hg X hX
  have h (Y : Matrix I I E) (hy : Y ∈ matrixRing v) : g • Y ∈ matrixRing v := by
    change g.val • Y ∈ matrixRing v
    rw [matrix_pull,show pull v g.val = v from hg]
    exact hy
  rw [framed_mem,chart_act,act,inv_formula]
  exact (matrixRing v).mul_mem ((matrixRing v).mul_mem (ht g) (h _ hX))
    (matrix_smul (hc _ _) (h _ (ht _)))

theorem stable_split (v : Place E) (hm : ∀ g : Gal(E/ℚ), inertial v g → g ∈ H)
    (h : R.TrivialAt (decomposition v H)) :
    ∃ B, R.Stable v B ∧ R.Quiet v B := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_,?_⟩
  · intro g hg X hX
    rw [framed_mem,hB g hg]
    change g.val • chart B X ∈ matrixRing v
    rw [matrix_pull,show pull v g.val = v from hg]
    exact hX
  · intro g hg X hX
    let b : H := ⟨g,hm g hg⟩
    have he := hB b (inertial_fixes hg) X
    rw [(R.fixed_iff _).mp hX] at he
    exact he.symm

theorem quiet_unramified {v : Place E} (h : Unramified v) (B : Frame I E) : R.Quiet v B :=
  fun g hg _ _ => by rw [h g hg,one_smul]

def Controlled (d : ℕ) : Prop :=
  (∀ (g h : H) (v : Place E), c.val g h ∈ localRing v ∧ (c.val g h)⁻¹ ∈ localRing v) ∧
  ∀ v : Place E, Large v d → ¬ Unramified v →
    (∀ g : Gal(E/ℚ), inertial v g → g ∈ H) ∧ R.TrivialAt (decomposition v H)

theorem frames {d : ℕ} (h : R.Controlled d) :
    ∃ B : Place E → Frame I E, {v | B v ≠ 1}.Finite ∧
      ∀ v, R.Stable v (B v) ∧ (Large v d → R.Quiet v (B v)) := by
  classical
  let S := {v : Place E | ¬ Unramified v} ∪ ⋃ g : H, {v | R.T g ∉ matrixRing v}
  have hs : S.Finite := (finite_ramified E).union (Set.finite_iUnion fun g => matrix_finite _)
  have he (v : Place E) : ∃ B : Frame I E, (v ∉ S → B = 1) ∧
      R.Stable v B ∧ (Large v d → R.Quiet v B) := by
    by_cases hv : v ∈ S
    · by_cases hl : Large v d ∧ ¬ Unramified v
      · obtain ⟨hm,ht⟩ := h.2 v hl.1 hl.2
        obtain ⟨B,hb,hq⟩ := R.stable_split v hm ht
        exact ⟨B,fun hn => (hn hv).elim,hb,fun _ => hq⟩
      · obtain ⟨B,hb⟩ := R.integral_frame v (fun g f => (h.1 g f v).1)
        exact ⟨B,fun hn => (hn hv).elim,R.stable_if v B hb (fun g f => (h.1 g f v).2),
          fun hc => R.quiet_unramified (by by_contra hu; exact hl ⟨hc,hu⟩) B⟩
    · have hu : Unramified v := by by_contra hf; exact hv (.inl hf)
      refine ⟨1,fun _ => rfl,R.stable_if v 1 ?_ (fun g f => (h.1 g f v).2),
        fun _ => R.quiet_unramified hu 1⟩
      intro g
      have ht : R.T g ∈ matrixRing v := by
        by_contra hn; exact hv (.inr (Set.mem_iUnion.mpr ⟨g,hn⟩))
      simpa [changeFrame,act_one] using ht
  choose B hB hb using he
  exact ⟨B,hs.subset (fun v hn => by by_contra hv; exact hn (hB v hv)),hb⟩

end Projective
end CrossedMatrices

/- # Obtaining the frame hypotheses from good reduction -/

namespace PrimeLift.Layer
open CrossedMatrices NumberField

variable {E P Q I : Type} [Field E] [NumberField E] [Group P] [Group Q]
    [Fintype I] [DecidableEq I] {p : ℕ} [hp : Fact p.Prime] {z : E}

def cycloFix (z : E) : Subgroup Gal(E/ℚ) := MulAction.stabilizer Gal(E/ℚ) z

theorem fixes_root (g : cycloFix z) : g • z = z := g.property

theorem inertia_in_cyclo {v : Place E} {d : ℕ} (hd : p ≤ d)
    (hv : Large v d) (hz : IsPrimitiveRoot z p)
    (g : Gal(E/ℚ)) (hg : inertial v g) : g ∈ cycloFix z := by
  let x : 𝓞 E := ⟨z,hz.isIntegral hp.out.pos⟩
  have hx : x^p = 1 := RingOfIntegers.ext (by
    change embed E (x^p) = embed E 1
    rw [map_pow,map_one]; exact hz.pow_eq_one)
  let f := Ideal.Quotient.mk v.asIdeal
  let : Field ((𝓞 E) ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hm : (p : (𝓞 E) ⧸ v.asIdeal) ≠ 0 := by
    rw [← map_natCast f]
    exact mt (Ideal.Quotient.eq_zero_iff_mem.mp) (hv p hp.out.pos hd)
  have he := torsion_rigidity f hm (x := g • x) (by rw [← smul_pow',hx,smul_one]) hx
    ((inertial_iff (Ideal.mk_ker (I := v.asIdeal)) g).mp hg x)
  exact congrArg RingOfIntegers.val he

theorem controlled (L : Layer p P Q) (U : Gal(E/ℚ) →* Q)
    (hz : IsPrimitiveRoot z p) {d : ℕ} (hd : p ≤ d)
    (hl : ∀ q : Nat.Primes, q.val ≠ p → ∀ f : 𝓞 E →+* Residue q, Local L U f)
    (R : Projective (L.multiplier (U.comp (cycloFix z).subtype) hz fixes_root) I) :
    R.Controlled d := by
  constructor
  · intro g h v
    let a := (L.factor (U.comp (cycloFix z).subtype) g h).val
    have hi := (hz.isIntegral hp.out.pos).pow a
    have hu : (z^a)⁻¹ ^ p = 1 := by rw [inv_pow,pow_right_comm,hz.pow_eq_one,one_pow,inv_one]
    exact ⟨local_of_integral v hi,local_of_integral v (IsIntegral.of_pow hp.out.pos
      (by change IsIntegral ℤ ((z^a)⁻¹ ^ p); rw [hu]; exact isIntegral_one))⟩
  · intro v hv hr
    refine ⟨inertia_in_cyclo hd hv hz,?_⟩
    obtain ⟨q,f,hf⟩ := place_residue v
    have hq : q.val ≠ p := by
      intro he
      apply hv p hp.out.pos hd
      rw [← hf,RingHom.mem_ker,map_natCast,← he,CharP.cast_eq_zero _ q.val]
    rcases hl q hq f with h|⟨l,ht⟩
    · exact (hr fun g hg => h g ((inertial_iff hf g).mp hg)).elim
    · let D := CrossedMatrices.decomposition v (cycloFix z)
      refine L.split_subgroup _ hz fixes_root R D
        (l.comp ((cycloFix z).subtype.comp D.subtype)) ?_
      intro g
      refine ht g.val.val (fun a ha => ?_)
      rw [← RingHom.mem_ker,hf,← pull_mem,show pull v g.val.val = v from g.property,
        ← hf,RingHom.mem_ker]
      exact ha

end PrimeLift.Layer

/- # Clearing a finite collection of denominators away from a given prime -/

namespace CrossedMatrices
open NumberField

theorem clear_finite {A J : Type} [CommMonoid A] (U : Submonoid A) (P : J → A → Prop)
    (hs : ∀ i r a, P i a → P i (r*a))
    (hf : {i | ¬ P i 1}.Finite) (h : ∀ i, ∃ a ∈ U, P i a) :
    ∃ a ∈ U, ∀ i, P i a := by
  suffices ∀ s : Set J, s.Finite → ∃ a ∈ U, ∀ i ∈ s, P i a by
    obtain ⟨a,ha,hp⟩ := this _ hf
    refine ⟨a,ha,fun i => ?_⟩
    by_cases hi : P i 1
    · simpa only [mul_one] using hs i a 1 hi
    · exact hp i hi
  intro s hsf
  induction s,hsf using Set.Finite.induction_on with
  | empty => exact ⟨1,U.one_mem,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨a,ha,hp⟩ := ih
    obtain ⟨r,hr,hi⟩ := h i
    refine ⟨r*a,U.mul_mem hr ha,?_⟩
    rintro j (rfl|hj)
    · rw [mul_comm]; exact hs _ _ _ hi
    · exact hs _ _ _ (hp j hj)

variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]

theorem shift_denominator (v w : Place E) (hne : w ≠ v) (x : E) :
    ∃ a : 𝓞 E, a ∉ v.asIdeal ∧ embed E a * x ∈ localRing w := by
  have hi : ¬ w.asIdeal ≤ v.asIdeal := fun h => hne (IsDedekindDomain.HeightOneSpectrum.ext
    (w.isMaximal.eq_of_le v.isMaximal.ne_top h))
  obtain ⟨a,ha,hv⟩ := Set.not_subset.mp hi
  by_cases hx : x = 0
  · exact ⟨a,hv,by simp [hx]⟩
  have hn : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  obtain ⟨n,h⟩ := WithZero.exists_exp_neg_natCast_lt (inv_ne_zero hn)
  have hl := (w.intValuation_le_pow_iff_mem (a^n) n).mpr (Ideal.pow_mem_pow ha n)
  refine ⟨a^n,v.asIdeal.primeCompl.pow_mem hv n,?_⟩
  rw [local_iff,map_mul,w.valuation_of_algebraMap]
  exact (mul_le_mul_left (hl.trans h.le) _).trans (inv_mul_cancel₀ hn).le

theorem shift_frame (v w : Place E) (hne : w ≠ v) (B : Frame I E) (X : Matrix I I E) :
    ∃ a : 𝓞 E, a ∉ v.asIdeal ∧ embed E a • X ∈ framed w B := by
  let P (i : I × I) (a : 𝓞 E) := embed E a * chart B X i.1 i.2 ∈ localRing w
  have hs (i : I × I) (r a : 𝓞 E) (h : P i a) : P i (r*a) := by
    unfold P
    rw [map_mul,mul_assoc]
    exact (localRing w).mul_mem (local_embed _ _) h
  obtain ⟨a,ha,he⟩ := clear_finite v.asIdeal.primeCompl P hs (Set.toFinite _)
    (fun i => shift_denominator v w hne _)
  refine ⟨a,ha,?_⟩
  rw [framed_mem,chart_smul]
  exact fun i j => he (i,j)

end CrossedMatrices

/- # Prime orbit representatives and the order determined by their frames -/

namespace CrossedMatrices
open NumberField
variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]
    {H : Subgroup Gal(E/ℚ)}

structure Represents (H : Subgroup Gal(E/ℚ)) (S : Set (Place E)) : Prop where
  cover : ∀ v, ∃ g : H, pull v g.val ∈ S
  unique : ∀ v ∈ S, ∀ g : H, pull v g.val ∈ S → pull v g.val = v

theorem representatives (H : Subgroup Gal(E/ℚ)) : ∃ S, Represents H S := by
  classical
  let O (v : Place E) := Set.range (fun g : H => pull v g.val)
  have hn (v : Place E) : (O v).Nonempty := ⟨v,1,pull_one _⟩
  let r (v : Place E) := (hn v).some
  have hr (v : Place E) : r v ∈ O v := (hn v).some_mem
  have he (v : Place E) (g : H) : r (pull v g.val) = r v := by
    have ho : O (pull v g.val) = O v := by
      ext w
      constructor
      · rintro ⟨h,rfl⟩
        exact ⟨g*h,pull_mul v _ _⟩
      · rintro ⟨h,rfl⟩
        exact ⟨g⁻¹*h,by
          change pull (pull v g.val) (g.val⁻¹*h.val) = _
          rw [← pull_mul,mul_inv_cancel_left]⟩
    unfold r
    congr 1
  have hfix (v : Place E) (hv : v ∈ Set.range r) : r v = v := by
    obtain ⟨w,rfl⟩ := hv
    obtain ⟨g,hg⟩ := hr w
    exact (congrArg r hg.symm).trans (he w g)
  refine ⟨Set.range r,fun v => ?_,fun v hv g hg => ?_⟩
  · obtain ⟨g,hg⟩ := hr v
    exact ⟨g,v,hg.symm⟩
  · exact (hfix _ hg).symm.trans ((he v g).trans (hfix v hv))

theorem framed_finite {B : Place E → Frame I E} (hb : {v | B v ≠ 1}.Finite)
    (X : Matrix I I E) : {v | X ∉ framed v (B v)}.Finite := by
  refine (hb.union (matrix_finite X)).subset fun v hv => ?_
  by_cases h : B v = 1
  · right; simpa only [Set.mem_ofPred_eq,framed_mem,h,chart_one] using hv
  · exact .inl h

namespace Projective
variable {c : Multiplier H E} (R : Projective c I)

noncomputable def order (S : Set (Place E)) (B : Place E → Frame I E) :
    Subring (Matrix I I E) where
  carrier := {X | R.Fixed X ∧ ∀ v ∈ S, X ∈ framed v (B v)}
  zero_mem' := ⟨R.fixedRing.zero_mem,fun v _ => (framed v (B v)).zero_mem⟩
  one_mem' := ⟨R.fixedRing.one_mem,fun v _ => (framed v (B v)).one_mem⟩
  add_mem' := fun ha hb => ⟨R.fixedRing.add_mem ha.1 hb.1,
    fun v h => (framed v (B v)).add_mem (ha.2 _ h) (hb.2 _ h)⟩
  neg_mem' := fun ha => ⟨R.fixedRing.neg_mem ha.1,fun v h => (framed v (B v)).neg_mem (ha.2 _ h)⟩
  mul_mem' := fun ha hb => ⟨R.fixedRing.mul_mem ha.1 hb.1,
    fun v h => (framed v (B v)).mul_mem (ha.2 _ h) (hb.2 _ h)⟩

theorem order_trace {S : Set (Place E)} (hs : Represents H S) {B : Place E → Frame I E}
    {X : Matrix I I E} (hX : X ∈ R.order S B) : X.trace ∈ whole E := by
  rw [local_global]
  intro v
  obtain ⟨g,hg⟩ := hs.cover v
  have h := (local_pull v g.val _).mpr (framed_trace (hX.2 _ hg))
  exact (show g.val • X.trace = X.trace from R.fixed_trace hX.1 g) ▸ h

end Projective
end CrossedMatrices

/- # Weak approximation for a framed order -/

namespace CrossedMatrices
open NumberField

variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]

theorem clear_integer (x : E) : ∃ a : ℤ, a ≠ 0 ∧ (a : E) * x ∈ whole E := by
  obtain ⟨a,ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) x (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  rw [Submonoid.smul_def,zsmul_eq_mul] at ha
  exact ⟨a,nonZeroDivisors.ne_zero a.property,⟨_,ha⟩,rfl⟩

theorem clear_integer_matrix (v : Place E) (B : Frame I E) (X : Matrix I I E) :
    ∃ a : ℤ, a ≠ 0 ∧ a • X ∈ framed v B := by
  let P (ij : I × I) (a : ℤ) := (a : E) * chart B X ij.1 ij.2 ∈ whole E
  have hs (i : I × I) (r a : ℤ) (h : P i a) : P i (r*a) := by
    unfold P
    rw [Int.cast_mul,mul_assoc]
    exact (whole E).mul_mem ⟨r,map_intCast _ _⟩ h
  obtain ⟨a,ha,h⟩ := clear_finite (nonZeroDivisors ℤ) P hs (Set.toFinite _)
    (fun i => by obtain ⟨a,ha,he⟩ := clear_integer (chart B X i.1 i.2)
                 exact ⟨a,mem_nonZeroDivisors_of_ne_zero ha,he⟩)
  refine ⟨a,nonZeroDivisors.ne_zero ha,?_⟩
  rw [framed_mem,map_zsmul,matrix_mem]
  intro i j
  rw [Matrix.smul_apply,zsmul_eq_mul]
  exact whole_le v (h (i,j))

namespace Projective
variable {H : Subgroup Gal(E/ℚ)} {c : Multiplier H E} (R : Projective c I)
    {B : Place E → Frame I E} {S : Set (Place E)}

theorem order_full (S : Set (Place E)) (hb : {v | B v ≠ 1}.Finite)
    {X : Matrix I I E} (hX : R.Fixed X) : ∃ a : ℤ, a ≠ 0 ∧ a • X ∈ R.order S B := by
  let P (v : Place E) (a : ℤ) := a • X ∈ framed v (B v)
  have hs (v : Place E) (r a : ℤ) (h : P v a) : P v (r*a) := by
    unfold P
    rw [mul_smul]
    exact (framed v (B v)).zsmul_mem h _
  have hf : {v | ¬ P v 1}.Finite := by simpa only [P,one_smul] using framed_finite hb X
  obtain ⟨a,ha,h⟩ := clear_finite (nonZeroDivisors ℤ) P hs hf (fun v => by
    obtain ⟨a,ha,he⟩ := clear_integer_matrix v (B v) X
    exact ⟨a,mem_nonZeroDivisors_of_ne_zero ha,he⟩)
  exact ⟨a,nonZeroDivisors.ne_zero ha,R.fixedRing.zsmul_mem hX _,fun v _ => h v⟩

def AllFrames (S : Set (Place E)) (B : Place E → Frame I E) (X : Matrix I I E) : Prop :=
  ∀ g : H, ∀ v ∈ S, R.act g X ∈ framed v (B v)

theorem spread (hs : Represents H S) (hb : {v | B v ≠ 1}.Finite)
    (hst : ∀ v, R.Stable v (B v)) {v : Place E} (hv : v ∈ S)
    {X : Matrix I I E} (hX : X ∈ framed v (B v)) :
    ∃ a : 𝓞 E, a ∉ v.asIdeal ∧ R.AllFrames S B (embed E a • X) := by
  let P (g : H) (w : Place E) (a : 𝓞 E) := w ∈ S →
    R.act g (embed E a • X) ∈ framed w (B w)
  have hm (g : H) (w : Place E) (r a : 𝓞 E) (h : P g w a) : P g w (r*a) := by
    intro hw
    rw [map_mul,mul_smul,R.act_smul]
    exact framed_smul (local_embed w (g.val • r)) (h hw)
  have he (g : H) (w : Place E) : ∃ a ∈ v.asIdeal.primeCompl, P g w a := by
    by_cases h : pull w g.val = v
    · refine ⟨1,v.asIdeal.primeCompl.one_mem,fun hw => ?_⟩
      have he := (hs.unique w hw g (h.symm ▸ hv)).symm.trans h
      subst w
      rw [map_one,one_smul]
      exact hst _ g h _ hX
    · have h' : w ≠ pull v g.val⁻¹ := by
        intro e
        apply h
        rw [e,← pull_mul,inv_mul_cancel,pull_one]
      obtain ⟨a,ha,he⟩ := shift_frame _ _ h' (B w) (R.act g X)
      refine ⟨g.val⁻¹ • a,ha,fun _ => ?_⟩
      rw [R.act_smul,smul_embed]
      change (g.val • (g.val⁻¹ • embed E a)) • _ ∈ _
      rw [smul_inv_smul]; exact he
  have hg (g : H) : ∃ a ∈ v.asIdeal.primeCompl, ∀ w, P g w a := by
    refine clear_finite _ _ (hm g) ((framed_finite hb (R.act g X)).subset ?_) (he g)
    intro w h hw
    exact h (fun _ => by rw [map_one,one_smul]; exact hw)
  exact clear_finite v.asIdeal.primeCompl (fun g a => ∀ w, P g w a)
    (fun g r a h w => hm g w r a (h w)) (Set.toFinite _) hg

end Projective
end CrossedMatrices

/- # Testing the integral trace dual against an orbit sum -/

namespace CrossedMatrices
open NumberField Matrix
variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]
    {H : Subgroup Gal(E/ℚ)} {c : Multiplier H E}

def inDual (O : Subring (Matrix I I E)) (X : Matrix I I E) : Prop :=
  ∀ Y ∈ O, fieldSum (X*Y).trace ∈ whole E

namespace Projective
variable (R : Projective c I) {B : Place E → Frame I E} {S : Set (Place E)}

theorem all_smul {X : Matrix I I E} (h : R.AllFrames S B X) (r : 𝓞 E) :
    R.AllFrames S B (embed E r • X) := by
  intro g v hv
  rw [R.act_smul]
  exact framed_smul (local_embed v (g.val • r)) (h _ _ hv)

theorem orbit_sum [Fintype H] {X : Matrix I I E} (h : R.AllFrames S B X) :
    (∑ g : H, R.act g X) ∈ R.order S B := by
  refine ⟨(R.fixed_iff _).mpr fun g => ?_,fun v hv =>
    (framed v (B v)).sum_mem fun j _ => h j v hv⟩
  change R.entry g _ = _
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun j => (R.act_comp g j X).symm

theorem orbit_trace [Fintype H] {X : Matrix I I E} (hx : R.Fixed X) (Y : Matrix I I E) :
    fieldSum (X * ∑ g : H, R.act g Y).trace = fieldSum ((Nat.card H : E) * (X*Y).trace) := by
  have h (g : H) : fieldSum (X * R.act g Y).trace = fieldSum (X*Y).trace := by
    have he := R.act_product g X Y
    rw [(R.fixed_iff _).mp hx] at he
    rw [← he,R.trace]
    exact fieldSum_act g.val _
  rw [Finset.mul_sum,Matrix.trace_sum,map_sum,Nat.card_eq_fintype_card,← nsmul_eq_mul,map_nsmul]
  simp only [h,Finset.sum_const,Finset.card_univ]

theorem order_test {X Y : Matrix I I E} (hx : R.Fixed X) (ht : inDual (R.order S B) X)
    (hY : R.AllFrames S B Y) : TraceIntegral ((Nat.card H : E) * (X*Y).trace) := by
  classical
  let : Fintype H := Fintype.ofFinite _
  intro a
  have h := ht _ (R.orbit_sum (R.all_smul hY a))
  rw [R.orbit_trace hx,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_left_comm] at h
  exact h

theorem framed_test (hs : Represents H S) (hb : {v | B v ≠ 1}.Finite)
    (hst : ∀ v, R.Stable v (B v)) {v : Place E} (hv : v ∈ S)
    {X Y : Matrix I I E} (hx : R.Fixed X) (ht : inDual (R.order S B) X)
    (hy : Y ∈ framed v (B v)) :
    ∃ a : 𝓞 E, a ∉ v.asIdeal ∧
      TraceIntegral (embed E a * ((Nat.card H : E) * (X*Y).trace)) := by
  obtain ⟨a,ha,he⟩ := R.spread hs hb hst hv hy
  have h := R.order_test hx ht he
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_left_comm] at h
  exact ⟨a,ha,h⟩

end Projective
end CrossedMatrices

/- # A uniform denominator for the dual of the order -/

namespace CrossedMatrices
open NumberField Matrix
variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]

def level (d : ℕ) := d.factorial ^ 3

theorem level_pos (d : ℕ) : 0 < level d := pow_pos (Nat.factorial_pos _) _

theorem enlarge_denominator {v : Place E} {l m : ℕ} (h : m ∣ l) {x : E}
    (hx : (m : E) * x ∈ localRing v) : (l : E) * x ∈ localRing v := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,mul_comm (m : E),mul_assoc]
  exact (localRing v).mul_mem (by rw [← map_natCast (embed E) k]; exact local_embed _ _) hx

theorem bound_entry {d : ℕ} (v : Place E) (hd : Nat.card Gal(E/ℚ) ≤ d)
    {m : ℕ} (hp : 0 < m) (hm : m ≤ d) {x : E}
    (h : Large v d → ∀ g : Gal(E/ℚ), inertial v g → g • x = x)
    (ht : ∃ a : 𝓞 E, a ∉ v.asIdeal ∧ TraceIntegral (embed E a * (m * x))) :
    (level d : E) * x ∈ localRing v := by
  obtain ⟨a,ha,he⟩ := ht
  rw [Nat.card_eq_fintype_card] at hd
  have hm' := Nat.dvd_factorial hp hm
  by_cases hv : Large v d
  · obtain ⟨q,f,hf⟩ := place_residue v
    have hq : d < q.val := by
      by_contra! hq'
      apply hv _ q.property.pos hq'
      rw [← hf,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero _ q.val]
    refine enlarge_denominator (hm'.trans (dvd_pow_self _ (by decide : 3 ≠ 0)))
      (bound_large v q.val (hd.trans_lt hq) f hf a ha _ he ?_)
    intro g hg
    rw [smul_mul',h hv g hg]
    change g (m : E) * x = _
    rw [map_natCast]
  · unfold Large at hv
    push Not at hv
    obtain ⟨q,hp',hq,hv⟩ := hv
    have hc := Nat.dvd_factorial (Fintype.card_pos (α := Gal(E/ℚ))) hd
    have hl : q * Fintype.card Gal(E/ℚ) * m ∣ level d := by
      rw [level,pow_succ,pow_two]
      exact mul_dvd_mul (mul_dvd_mul (Nat.dvd_factorial hp' hq) hc) hm'
    apply enlarge_denominator hl
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact bound_small v q hp'.ne' hv a ha _ he

theorem test_matrix (v : Place E) (B : Frame I E) (X : Matrix I I E) (i j : I) :
    ∃ Y ∈ framed v B, (X*Y).trace = chart B X i j := by
  refine ⟨(chart B).symm (single j i 1),?_,?_⟩
  · rw [framed_mem,RingEquiv.apply_symm_apply,matrix_mem]
    intro k l
    rw [Matrix.single_apply]; split <;> simp
  · rw [← chart_trace B,map_mul,RingEquiv.apply_symm_apply,Matrix.trace_mul_comm,
      Matrix.trace_single_mul,one_smul]

namespace Projective
variable {H : Subgroup Gal(E/ℚ)} {c : Multiplier H E} (R : Projective c I)

theorem bound_dual {d : ℕ} (hd : Nat.card Gal(E/ℚ) ≤ d)
    {S : Set (Place E)} (hs : Represents H S) {B : Place E → Frame I E}
    (hb : {v | B v ≠ 1}.Finite) (hst : ∀ v, R.Stable v (B v))
    (hq : ∀ v, Large v d → R.Quiet v (B v))
    {X : Matrix I I E} (hx : R.Fixed X) (ht : inDual (R.order S B) X) :
    level d • X ∈ R.order S B := by
  refine ⟨R.fixedRing.nsmul_mem hx _,fun v hv => ?_⟩
  rw [framed_mem,map_nsmul,matrix_mem]
  intro i j
  rw [Matrix.smul_apply,nsmul_eq_mul]
  obtain ⟨Y,hy,he⟩ := test_matrix v (B v) X i j
  have hf := R.framed_test hs hb hst hv hx ht hy
  rw [he] at hf
  refine bound_entry v hd Nat.card_pos ((Nat.card_le_card_of_injective H.subtype H.subtype_injective).trans hd) ?_ hf
  intro hl g hg
  exact congrArg (fun M : Matrix I I E => M i j) (hq v hl g hg X hx)

end Projective
end CrossedMatrices

/- # Existence of a full order with uniformly bounded trace dual -/

namespace CrossedMatrices
open NumberField Matrix
variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]
    {H : Subgroup Gal(E/ℚ)} {c : Multiplier H E}

structure OrderData (R : Projective c I) (N : ℕ) (O : Subring (Matrix I I E)) : Prop where
  fixed : ∀ X ∈ O, R.Fixed X
  full : ∀ X, R.Fixed X → ∃ a : ℤ, a ≠ 0 ∧ a • X ∈ O
  integral : ∀ X ∈ O, X.trace ∈ whole E
  dual : ∀ X, R.Fixed X → inDual O X → N • X ∈ O

theorem Projective.bounded_order (R : Projective c I) {d : ℕ}
    (hd : Nat.card Gal(E/ℚ) ≤ d) (hc : R.Controlled d) :
    ∃ O, OrderData R (level d) O := by
  obtain ⟨B,hb,h⟩ := R.frames hc
  obtain ⟨S,hs⟩ := representatives H
  refine ⟨R.order S B,fun _ hX => hX.1,fun _ => R.order_full S hb,
    fun _ hX => R.order_trace hs hX,?_⟩
  exact fun _ => R.bound_dual hd hs hb (fun v => (h v).1) (fun v => (h v).2)

end CrossedMatrices

/- # A bound for successive minima in a cube

The following sections are from the solution to Erdős 245 on Left to Solve,
identified through declaration 151346 in the LTS Wiki.
The source adapts plby/lean-proofs at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
credited to Codex and GPT-5.6 Sol. Copyright (c) 2026 Boris Alexeev.
Distributed under the Apache License, Version 2.0. See LICENSE.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63ad53ec854e82b5bc0640c4ff53c9ecdb12a033/proofs/Erdos245.erdos_245.lean#L2903-L3974 (via LTS Wiki)
section Erdos407_AdelicMinkowski

/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
namespace Erdos407.AdelicMinkowski

open scoped BigOperators Matrix NNReal ENNReal Pointwise
open MeasureTheory Module Submodule Set

/-- A closed coordinate box centered at the origin. -/
def realBox {n : ℕ} (r : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (-r) r

/-- A concrete upper certificate for the product of the successive minima of
a symmetric coordinate box with respect to a specified lattice: it gives `n`
independent lattice points, the scale at which each enters the box, and a
bound for the product of those scales. -/
structure SuccessiveProductCertificate {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ))
    (r : Fin n → ℝ) (B : ℝ) where
  scale : Fin n → ℝ
  point : Fin n → Fin n → ℝ
  scale_nonneg : ∀ i, 0 ≤ scale i
  point_mem : ∀ i, point i ∈ Λ
  independent : LinearIndependent ℝ point
  mem_scaledBox : ∀ i, point i ∈ realBox (scale i • r)
  product_le : ∏ i, scale i ≤ B

end Erdos407.AdelicMinkowski

end Erdos407_AdelicMinkowski

section Erdos407_Primitive

/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/


/-
# Primitive integral representatives of rational projective points

This file supplies the elementary normalization layer used in the proof of
Erdős Problem 407.  A nonzero vector over `ℚ` is cleared of denominators and
then divided by the gcd of its integral coordinates.  We characterize
primitivity by a Bézout identity; this makes uniqueness up to sign especially
convenient to use.
-/

namespace Erdos407.Primitive

open scoped BigOperators LinearAlgebra.Projectivization

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise coercion of an integral vector to a rational vector. -/
def intCastVec (z : ι → ℤ) : ι → ℚ := fun i => z i

omit [Fintype ι] in
@[simp] theorem intCastVec_apply (z : ι → ℤ) (i : ι) :
    intCastVec z i = (z i : ℚ) := rfl

/-- A finite integral vector is primitive when its coordinates have a
Bézout combination equal to one. -/
def IsPrimitive (z : ι → ℤ) : Prop :=
  ∃ u : ι → ℤ, ∑ i, u i * z i = 1

theorem IsPrimitive.ne_zero {z : ι → ℤ} (hz : IsPrimitive z) : z ≠ 0 := by
  rintro rfl
  simp [IsPrimitive] at hz

/-- The (nonnegative) gcd of the coordinates of an integral vector. -/
def content (z : ι → ℤ) : ℤ := Finset.univ.gcd z

theorem content_dvd (z : ι → ℤ) (i : ι) : content z ∣ z i := by
  exact Finset.gcd_dvd (Finset.mem_univ i)

theorem content_ne_zero {z : ι → ℤ} (hz : z ≠ 0) : content z ≠ 0 := by
  rw [content, Finset.gcd_ne_zero_iff]
  simpa [funext_iff] using hz

/-- Divide an integral vector by the gcd of all its coordinates. -/
def divideContent (z : ι → ℤ) : ι → ℤ := fun i => z i / content z

theorem content_mul_divideContent (z : ι → ℤ) (i : ι) :
    content z * divideContent z i = z i := by
  rw [mul_comm]
  exact Int.ediv_mul_cancel (content_dvd z i)

omit [Fintype ι] in
private theorem exists_bezout_finset (s : Finset ι) (z : ι → ℤ) :
    ∃ u : ι → ℤ, ∑ i ∈ s, u i * z i = s.gcd z := by
  classical
  induction s using Finset.induction with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨u, hu⟩ := ih
      let A : ℤ := Int.gcdA (z a) (s.gcd z)
      let B : ℤ := Int.gcdB (z a) (s.gcd z)
      refine ⟨fun i => if i = a then A else B * u i, ?_⟩
      rw [Finset.sum_insert ha, Finset.gcd_insert]
      simp only [if_pos]
      have hsum :
          (∑ i ∈ s, (if i = a then A else B * u i) * z i) =
            B * s.gcd z := by
        calc
          (∑ i ∈ s, (if i = a then A else B * u i) * z i) =
              ∑ i ∈ s, B * (u i * z i) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [if_neg (by intro hia; subst i; exact ha hi)]
                ring
          _ = B * ∑ i ∈ s, u i * z i := by
                rw [Finset.mul_sum]
          _ = B * s.gcd z := by rw [hu]
      rw [hsum]
      dsimp [A, B]
      rw [mul_comm B, mul_comm (Int.gcdA (z a) (s.gcd z))]
      exact (Int.gcd_eq_gcd_ab (z a) (s.gcd z)).symm

theorem isPrimitive_of_content_eq_one {z : ι → ℤ} (hz : content z = 1) :
    IsPrimitive z := by
  obtain ⟨u, hu⟩ := exists_bezout_finset Finset.univ z
  have hu' : ∑ i, u i * z i = content z := by
    simpa [content] using hu
  exact ⟨u, hu'.trans hz⟩

theorem divideContent_primitive {z : ι → ℤ} (hz : z ≠ 0) :
    IsPrimitive (divideContent z) := by
  apply isPrimitive_of_content_eq_one
  rw [content]
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem divideContent_ne_zero {z : ι → ℤ} (hz : z ≠ 0) :
    divideContent z ≠ 0 := (divideContent_primitive hz).ne_zero

/-- Two nonzero rational vectors are projectively equivalent when one is a
nonzero scalar multiple of the other. -/
def ProjectivelyEquivalent (x y : ι → ℚ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ x = q • y

omit [Fintype ι] in
theorem ProjectivelyEquivalent.refl {x : ι → ℚ} (_hx : x ≠ 0) :
    ProjectivelyEquivalent x x := ⟨1, one_ne_zero, by simp⟩

omit [Fintype ι] in
theorem ProjectivelyEquivalent.symm {x y : ι → ℚ}
    (h : ProjectivelyEquivalent x y) : ProjectivelyEquivalent y x := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨q⁻¹, inv_ne_zero hq, ?_⟩
  ext i
  simp [hq]

omit [Fintype ι] in
theorem ProjectivelyEquivalent.trans {x y z : ι → ℚ}
    (hxy : ProjectivelyEquivalent x y) (hyz : ProjectivelyEquivalent y z) :
    ProjectivelyEquivalent x z := by
  obtain ⟨q, hq, rfl⟩ := hxy
  obtain ⟨r, hr, rfl⟩ := hyz
  refine ⟨q * r, mul_ne_zero hq hr, ?_⟩
  simp [smul_smul]

/- ## Preservation of equations and nondegenerate subsums -/

/- ## Uniqueness of primitive representatives -/

/- ## A primitive representative chosen for each projective point -/

end Erdos407.Primitive

end Erdos407_Primitive

section Erdos407_PrimitiveExtension

namespace Erdos407.PrimitiveExtension

open scoped BigOperators
open Module

noncomputable section

/-- The integral linear functional represented by an integral row vector. -/
def dotLinear {n : ℕ} (u : Fin n → ℤ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun z := ∑ i, u i * z i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_left_comm]

@[simp] theorem dotLinear_apply {n : ℕ} (u z : Fin n → ℤ) :
    dotLinear u z = ∑ i, u i * z i := rfl

/-- A nonzero vector of least positive homogeneous gauge in an integral
lattice is primitive.  The gauge need not satisfy any triangle inequality. -/
theorem isPrimitive_of_minimal_gauge {n : ℕ} (z : Fin n → ℤ)
    (hz : z ≠ 0) (μ : (Fin n → ℤ) → ℝ)
    (hμpos : ∀ x ≠ 0, 0 < μ x)
    (hμhom : ∀ (c : ℤ), 0 < c → ∀ x, μ (c • x) = (c : ℝ) * μ x)
    (hmin : ∀ x ≠ 0, μ z ≤ μ x) :
    Erdos407.Primitive.IsPrimitive z := by
  let c : ℤ := Erdos407.Primitive.content z
  have hc0 : 0 ≤ c := by
    have hn := Finset.normalize_gcd (s := Finset.univ) (f := z)
    have habs : |c| = c := by
      rw [Int.abs_eq_normalize]
      exact hn
    rw [← habs]
    exact abs_nonneg c
  have hcne : c ≠ 0 := Erdos407.Primitive.content_ne_zero hz
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcne)
  suffices hc : c = 1 by
    apply Erdos407.Primitive.isPrimitive_of_content_eq_one
    exact hc
  by_contra hc
  have hc2 : (2 : ℤ) ≤ c := by omega
  let z' : Fin n → ℤ := Erdos407.Primitive.divideContent z
  have hz' : z' ≠ 0 := Erdos407.Primitive.divideContent_ne_zero hz
  have hz_eq : z = c • z' := by
    funext i
    exact (Erdos407.Primitive.content_mul_divideContent z i).symm
  have hscale : μ z = (c : ℝ) * μ z' := by
    rw [hz_eq]
    exact hμhom c hcpos z'
  have hle : μ z ≤ μ z' := hmin z' hz'
  have hz'pos : 0 < μ z' := hμpos z' hz'
  have hc2r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  rw [hscale] at hle
  nlinarith

/-- A primitive integral vector can be made the zeroth vector of an integral basis. -/
theorem exists_basis_zero_eq_of_isPrimitive {n : ℕ} (hn : 0 < n)
    (z : Fin n → ℤ) (hz : Erdos407.Primitive.IsPrimitive z) :
    ∃ b : Basis (Fin n) ℤ (Fin n → ℤ), b ⟨0, hn⟩ = z := by
  obtain ⟨u, hu⟩ := hz
  let f : (Fin n → ℤ) →ₗ[ℤ] ℤ := dotLinear u
  have hfz : f z = 1 := by
    simpa [f, dotLinear] using hu
  let K : Submodule ℤ (Fin n → ℤ) := LinearMap.ker f
  let kb := K.basisOfPid (Pi.basisFun ℤ (Fin n))
  let k : ℕ := kb.1
  let bK : Basis (Fin k) ℤ K := kb.2
  have hli : ∀ (c : ℤ), ∀ x ∈ K, c • z + x = 0 → c = 0 := by
    intro c x hx hzero
    have hx0 : f x = 0 := by
      exact (LinearMap.mem_ker.mp hx)
    have h : f (c • z + x) = f 0 := congr_arg f hzero
    rw [map_add, map_smul, hfz, hx0, map_zero] at h
    simpa using h
  have hsp : ∀ x : Fin n → ℤ, ∃ c : ℤ, x + c • z ∈ K := by
    intro x
    refine ⟨-f x, ?_⟩
    apply LinearMap.mem_ker.mpr
    rw [map_add, map_smul, hfz]
    simp
  let b' : Basis (Fin (k + 1)) ℤ (Fin n → ℤ) :=
    Basis.mkFinCons z bK hli hsp
  have hb'0 : b' 0 = z := by
    simp [b', Basis.coe_mkFinCons]
  have hkn : k + 1 = n := by
    have hc := Fintype.card_congr (b'.indexEquiv (Pi.basisFun ℤ (Fin n)))
    simpa using hc
  let b : Basis (Fin n) ℤ (Fin n → ℤ) := b'.reindex (finCongr hkn)
  refine ⟨b, ?_⟩
  simp only [b, Basis.reindex_apply]
  have hzero : (finCongr hkn).symm ⟨0, hn⟩ = (0 : Fin (k + 1)) := by
    apply Fin.ext
    rfl
  rw [hzero, hb'0]

/-- Integral coordinates identify the `ℤ`-span of a real basis with the
standard free integral module. -/
def zspanCoordEquiv {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ E) :
    Submodule.span ℤ (Set.range b) ≃ₗ[ℤ] (Fin n → ℤ) :=
  (b.restrictScalars ℤ).repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n))

/-- The canonical integral basis of the `ℤ`-span of a real basis.  Its
coordinate equivalence is `zspanCoordEquiv`. -/
def zspanBasis {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ E) :
    Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b)) :=
  b.restrictScalars ℤ

@[simp] theorem zspanBasis_apply_coe {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (b : Basis (Fin n) ℝ E) (i : Fin n) :
    ((zspanBasis b i : Submodule.span ℤ (Set.range b)) : E) = b i := by
  exact b.restrictScalars_apply ℤ i

@[simp] theorem zspanCoordEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (b : Basis (Fin n) ℝ E)
    (x : Submodule.span ℤ (Set.range b)) (i : Fin n) :
    zspanCoordEquiv b x i = (b.restrictScalars ℤ).repr x i := by
  rfl

/-- A shortest nonzero point in the integral span of a real basis is
primitive in lattice coordinates, and it extends to an integral basis with
that point as its zeroth vector. -/
theorem shortest_zspan_vector_primitive_and_extends
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : 0 < n)
    (b : Basis (Fin n) ℝ E)
    (v : Submodule.span ℤ (Set.range b)) (hv : v ≠ 0)
    (μ : Submodule.span ℤ (Set.range b) → ℝ)
    (hμpos : ∀ x ≠ 0, 0 < μ x)
    (hμhom : ∀ (c : ℤ), 0 < c → ∀ x, μ (c • x) = (c : ℝ) * μ x)
    (hmin : ∀ x ≠ 0, μ v ≤ μ x) :
    Erdos407.Primitive.IsPrimitive (zspanCoordEquiv b v) ∧
      ∃ B : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b)),
        B ⟨0, hn⟩ = v := by
  let e := zspanCoordEquiv b
  let z : Fin n → ℤ := e v
  have hz : z ≠ 0 := by
    intro hz0
    apply hv
    apply e.injective
    simpa [z] using hz0
  let ν : (Fin n → ℤ) → ℝ := fun x => μ (e.symm x)
  have hνpos : ∀ x ≠ 0, 0 < ν x := by
    intro x hx
    apply hμpos
    simpa using e.symm.injective.ne hx
  have hνhom : ∀ (c : ℤ), 0 < c → ∀ x, ν (c • x) = (c : ℝ) * ν x := by
    intro c hc x
    dsimp [ν]
    rw [map_smul]
    exact hμhom c hc (e.symm x)
  have hνmin : ∀ x ≠ 0, ν z ≤ ν x := by
    intro x hx
    dsimp [ν, z]
    rw [e.symm_apply_apply]
    apply hmin
    simpa using e.symm.injective.ne hx
  have hzprim : Erdos407.Primitive.IsPrimitive z :=
    isPrimitive_of_minimal_gauge z hz ν hνpos hνhom hνmin
  refine ⟨hzprim, ?_⟩
  obtain ⟨B, hB⟩ := exists_basis_zero_eq_of_isPrimitive hn z hzprim
  refine ⟨B.map e.symm, ?_⟩
  rw [Basis.map_apply, hB]
  exact e.symm_apply_apply v

end

end Erdos407.PrimitiveExtension

end Erdos407_PrimitiveExtension

section Erdos407_MinkowskiSecondBox

/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/




/-
# A non-sharp upper half of Minkowski's second theorem for boxes

This file proves the form of Minkowski's second theorem needed in the
three-place argument.  The proof is by dimension induction.  At each step a
shortest primitive lattice vector is made the first vector of an integral
basis, one coordinate on which its box norm is attained is deleted, and the
remaining lattice is projected along that vector.  Rounding the coefficient
of a lifted point costs at most one half of the shortest vector.  This gives
the harmless recurrence `C (n+1) = 2^n C n`.
-/

namespace Erdos407.MinkowskiSecondBox

open scoped BigOperators Matrix
open Erdos407.AdelicMinkowski Set Module Submodule

/-- The dimension-only loss in the coordinate-projection proof. -/
noncomputable def minkowskiSecondConstant (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n * (n - 1) / 2)

@[simp] theorem minkowskiSecondConstant_zero : minkowskiSecondConstant 0 = 1 := by
  simp [minkowskiSecondConstant]

@[simp] theorem minkowskiSecondConstant_one : minkowskiSecondConstant 1 = 1 := by
  simp [minkowskiSecondConstant]

/-- A full lattice has a shortest nonzero vector for the sup norm. -/
theorem exists_shortest_nonzero_of_basis {n : ℕ}
    (b : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ)) :
    ∃ v : Fin (n + 1) → ℝ,
      v ∈ Submodule.span ℤ (Set.range b) ∧ v ≠ 0 ∧
        ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → ‖v‖ ≤ ‖x‖ := by
  classical
  let e : Fin (n + 1) := 0
  have hbe_mem : b e ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.subset_span ⟨e, rfl⟩
  have hbe_ne : b e ≠ 0 := b.ne_zero e
  let S : Set (Fin (n + 1) → ℝ) :=
    Metric.closedBall 0 ‖b e‖ ∩ Submodule.span ℤ (Set.range b)
  have hSfin : S.Finite := by
    exact ZSpan.setFinite_inter b Metric.isBounded_closedBall
  let T : Set (Fin (n + 1) → ℝ) := {x ∈ S | x ≠ 0}
  have hTfin : T.Finite := hSfin.subset (by intro x hx; exact hx.1)
  have hbeS : b e ∈ S := by
    refine ⟨?_, hbe_mem⟩
    simp
  have hTne : T.Nonempty := ⟨b e, hbeS, hbe_ne⟩
  obtain ⟨v, hvT, hvmin⟩ := Set.exists_min_image T norm hTfin hTne
  refine ⟨v, hvT.1.2, hvT.2, ?_⟩
  intro x hxL hx0
  by_cases hxle : ‖x‖ ≤ ‖b e‖
  · exact hvmin x ⟨⟨by simpa [Metric.mem_closedBall] using hxle, hxL⟩, hx0⟩
  · have hvle : ‖v‖ ≤ ‖b e‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hvT.1.1
    exact hvle.trans (le_of_not_ge hxle)

/-- Any integral basis of the same full lattice has the same absolute real
determinant. -/
theorem abs_det_zspan_basis_eq {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (B : Basis (Fin n) ℤ (span ℤ (Set.range b))) :
    |(Matrix.of (((↑) : span ℤ (Set.range b) → (Fin n → ℝ)) ∘ B)).det| =
      |(Matrix.of b).det| := by
  let L : Submodule ℤ (Fin n → ℝ) := span ℤ (Set.range b)
  have hB := ZLattice.covolume_eq_det L B
  have hb := ZLattice.covolume_eq_det L
    (Erdos407.PrimitiveExtension.zspanBasis b)
  calc
    |(Matrix.of (((↑) : L → (Fin n → ℝ)) ∘ B)).det| =
        ZLattice.covolume L := hB.symm
    _ = |(Matrix.of (((↑) : L → (Fin n → ℝ)) ∘
        Erdos407.PrimitiveExtension.zspanBasis b)).det| := hb
    _ = |(Matrix.of b).det| := by
      congr 2
      ext i j
      simp [L]

/-- Cast an integral coordinate vector to a real coordinate vector. -/
def intCastVec {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ :=
  fun i ↦ (z i : ℝ)

@[simp] theorem intCastVec_zero {n : ℕ} :
    intCastVec (0 : Fin n → ℤ) = 0 := by
  funext i
  simp [intCastVec]

@[simp] theorem intCastVec_add {n : ℕ} (z w : Fin n → ℤ) :
    intCastVec (z + w) = intCastVec z + intCastVec w := by
  funext i
  simp [intCastVec]

@[simp] theorem intCastVec_smul {n : ℕ} (a : ℤ) (z : Fin n → ℤ) :
    intCastVec (a • z) = (a : ℝ) • intCastVec z := by
  funext i
  simp [intCastVec]

/-- The sup norm is membership in a symmetric unit coordinate box. -/
theorem mem_realBox_const_iff_norm_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (x : Fin n → ℝ) :
    x ∈ realBox (fun _ ↦ s) ↔ ‖x‖ ≤ s := by
  rw [pi_norm_le_iff_of_nonneg hs]
  constructor
  · intro hx i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx.1 i, hx.2 i⟩
  · intro hx
    constructor <;> intro i
    · have hi := hx i
      rw [Real.norm_eq_abs, abs_le] at hi
      exact hi.1
    · have hi := hx i
      rw [Real.norm_eq_abs, abs_le] at hi
      exact hi.2

/-- The rounding operation used when lifting a projected lattice point. -/
noncomputable def roundedCoefficient (a : ℝ) : ℤ := round a

theorem abs_sub_roundedCoefficient_le_half (a : ℝ) :
    |a - (roundedCoefficient a : ℝ)| ≤ (1 : ℝ) / 2 := by
  simpa [roundedCoefficient] using abs_sub_round a

/-- Delete the coordinate `h` after projecting along `v` to the hyperplane
whose `h`-coordinate is zero. -/
noncomputable def deleteProjection {n : ℕ} (h : Fin (n + 1))
    (v x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ x (h.succAbove i) - (x h / v h) * v (h.succAbove i)

/-- `deleteProjection` bundled as a real linear map in its point argument. -/
noncomputable def deleteProjectionLinear {n : ℕ} (h : Fin (n + 1))
    (v : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := deleteProjection h v
  map_add' x y := by
    funext i
    simp only [deleteProjection, Pi.add_apply]
    ring
  map_smul' a x := by
    funext i
    simp [deleteProjection]
    ring

@[simp] theorem deleteProjectionLinear_apply {n : ℕ} (h : Fin (n + 1))
    (v x : Fin (n + 1) → ℝ) :
    deleteProjectionLinear h v x = deleteProjection h v x := rfl

theorem deleteProjection_add_smul {n : ℕ} (h : Fin (n + 1))
    (v x : Fin (n + 1) → ℝ) (a : ℝ) (hvh : v h ≠ 0) :
    deleteProjection h v (x + a • v) = deleteProjection h v x := by
  funext i
  simp only [deleteProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem deleteProjection_self {n : ℕ} (h : Fin (n + 1))
    (v : Fin (n + 1) → ℝ) (hvh : v h ≠ 0) :
    deleteProjection h v v = 0 := by
  funext i
  simp [deleteProjection, hvh]

theorem abs_apply_le_norm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  have hi := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp (le_refl ‖x‖) i
  simpa only [Real.norm_eq_abs] using hi

/-- If `h` is a coordinate on which the sup norm of `v` is attained, then a
point whose deleted projection has norm at most `t` can be reduced modulo
`v` into the box of radius `t + ‖v‖/2`. -/
theorem reducedLift_apply_le {n : ℕ} (h : Fin (n + 1))
    (v x : Fin (n + 1) → ℝ) (t a : ℝ)
    (hh : |v h| = ‖v‖) (hvh : v h ≠ 0)
    (ha : |x h / v h + a| ≤ (1 : ℝ) / 2)
    (hx : ‖deleteProjection h v x‖ ≤ t) :
    ‖x + a • v‖ ≤ t + ‖v‖ / 2 := by
  have ht : 0 ≤ t := (norm_nonneg _).trans hx
  rw [pi_norm_le_iff_of_nonneg (add_nonneg ht (by positivity))]
  rw [h.forall_iff_succAbove]
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have heq : x h + a * v h = (x h / v h + a) * v h := by
      field_simp
    rw [heq, abs_mul, hh]
    calc
      |x h / v h + a| * ‖v‖ ≤ ((1 : ℝ) / 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ha (norm_nonneg v)
      _ ≤ t + ‖v‖ / 2 := by linarith
  · intro j
    have hproj : |deleteProjection h v x j| ≤ t := by
      simpa only [Real.norm_eq_abs] using
        (abs_apply_le_norm (deleteProjection h v x) j).trans hx
    have hv : |v (h.succAbove j)| ≤ ‖v‖ :=
      abs_apply_le_norm v (h.succAbove j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have hdecomp : x (h.succAbove j) + a * v (h.succAbove j) =
        deleteProjection h v x j +
          (x h / v h + a) * v (h.succAbove j) := by
      rw [deleteProjection]
      ring
    rw [hdecomp]
    calc
      |deleteProjection h v x j + (x h / v h + a) * v (h.succAbove j)| ≤
          |deleteProjection h v x j| +
            |x h / v h + a| * |v (h.succAbove j)| := by
            simpa only [abs_mul] using
              abs_add_le (deleteProjection h v x j)
                ((x h / v h + a) * v (h.succAbove j))
      _ ≤ t + ((1 : ℝ) / 2) * ‖v‖ := by
        exact add_le_add hproj
          (mul_le_mul ha hv (abs_nonneg _) (by norm_num))
      _ = t + ‖v‖ / 2 := by ring

/- ## The coordinate quotient determinant -/

/-- The elementary column shear which kills row `h` in every column except
the first one. -/
noncomputable def tailShear {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦
    if j = 0 then (if i = 0 then 1 else 0)
    else if i = 0 then -(B h j / B h 0)
    else if i = j then 1 else 0

@[simp] theorem tailShear_apply_zero_zero {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    tailShear h B 0 0 = 1 := by simp [tailShear]

@[simp] theorem tailShear_apply_succ_zero {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin n) :
    tailShear h B i.succ 0 = 0 := by simp [tailShear]

@[simp] theorem tailShear_apply_zero_succ {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin n) :
    tailShear h B 0 j.succ = -(B h j.succ / B h 0) := by simp [tailShear]

@[simp] theorem tailShear_apply_succ_succ {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    tailShear h B i.succ j.succ = if i = j then 1 else 0 := by
  simp [tailShear]

theorem tailShear_det {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (tailShear h B).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = 0
    · subst i
      simp [tailShear]
    · simp [tailShear, hi]
  · intro i j hji
    have hi0 : i ≠ 0 := by
      intro hi
      subst i
      exact (not_lt_of_ge (Fin.zero_le j)) hji
    have hij : i ≠ j := ne_of_gt hji
    simp [tailShear, hi0, hij]

/-- The projected tail matrix after deleting row `h`. -/
noncomputable def projectedTail {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ B (h.succAbove i) j.succ -
    (B h j.succ / B h 0) * B (h.succAbove i) 0

theorem mul_tailShear_apply_zero {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    (B * tailShear h B) i 0 = B i 0 := by
  simp [Matrix.mul_apply, tailShear]

theorem mul_tailShear_apply_succ {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (j : Fin n) :
    (B * tailShear h B) i j.succ =
      B i j.succ - (B h j.succ / B h 0) * B i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, tailShear]
  ring

theorem mul_tailShear_pivot_succ {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : B h 0 ≠ 0)
    (j : Fin n) :
    (B * tailShear h B) h j.succ = 0 := by
  rw [mul_tailShear_apply_succ]
  field_simp
  ring

theorem mul_tailShear_minor {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (B * tailShear h B).submatrix h.succAbove Fin.succ = projectedTail h B := by
  ext i j
  simp [projectedTail, mul_tailShear_apply_succ]

/-- Exact covolume factor for the coordinate quotient. -/
theorem abs_det_eq_abs_pivot_mul_abs_det_projectedTail {n : ℕ}
    (h : Fin (n + 1)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hB : B h 0 ≠ 0) :
    |B.det| = |B h 0| * |(projectedTail h B).det| := by
  have hdetC : (B * tailShear h B).det = B.det := by
    simp [Matrix.det_mul, tailShear_det]
  have hminor :
      (B * tailShear h B).submatrix h.succAbove (Fin.succAbove 0) =
        projectedTail h B := by
    simpa using mul_tailShear_minor h B
  have hLaplace := Matrix.det_succ_row (B * tailShear h B) h
  rw [Fin.sum_univ_succ] at hLaplace
  rw [mul_tailShear_apply_zero] at hLaplace
  simp_rw [mul_tailShear_pivot_succ h B hB] at hLaplace
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hLaplace
  rw [hdetC] at hLaplace
  rw [hminor] at hLaplace
  rw [hLaplace, abs_mul, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]

end Erdos407.MinkowskiSecondBox

end Erdos407_MinkowskiSecondBox

section Erdos407_MinkowskiSecondBoxBasis

/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/


/-
# The projected-tail basis for the box reduction

The coordinate projection in `MinkowskiSecondBox` has nonsingular tail
matrix whenever the original matrix and chosen pivot are nonsingular.  This
module packages its columns as a real basis for the induction step.
-/

namespace Erdos407.MinkowskiSecondBox

open Module

/-- The projected tail matrix is nonsingular. -/
theorem projectedTail_det_ne_zero {n : ℕ}
    (h : Fin (n + 1)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdet : B.det ≠ 0) (hB : B h 0 ≠ 0) :
    (projectedTail h B).det ≠ 0 := by
  intro hq
  have habs := abs_det_eq_abs_pivot_mul_abs_det_projectedTail h B hB
  rw [hq, abs_zero, mul_zero] at habs
  exact hdet (abs_eq_zero.mp habs)

/-- The columns of the projected tail matrix, as a real basis. -/
noncomputable def projectedTailBasis {n : ℕ}
    (h : Fin (n + 1)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdet : B.det ≠ 0) (hB : B h 0 ≠ 0) :
    Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (projectedTail h B).col
    (Matrix.linearIndependent_cols_of_det_ne_zero
      (projectedTail_det_ne_zero h B hdet hB))
    (by simp)

@[simp] theorem projectedTailBasis_apply {n : ℕ}
    (h : Fin (n + 1)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdet : B.det ≠ 0) (hB : B h 0 ≠ 0) (j : Fin n) :
    projectedTailBasis h B hdet hB j = (projectedTail h B).col j := by
  simp [projectedTailBasis]

end Erdos407.MinkowskiSecondBox

end Erdos407_MinkowskiSecondBoxBasis

section Erdos407_MinkowskiSecondBoxGlue

/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/


/-
# Coordinate quotient glue for the box form of Minkowski's second theorem

This file records the compatibility of an integral combination of the tail
columns of a matrix with the coordinate quotient used in
`MinkowskiSecondBox`.
-/

namespace Erdos407.MinkowskiSecondBox

open scoped BigOperators Matrix
open Erdos407.AdelicMinkowski Set Module Submodule

/-- The lift to the original space of an integral vector in the tail-column
coordinates.  Its first coordinate in the matrix basis is zero. -/
def rawTailLift {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (z : Fin n → ℤ) : Fin (n + 1) → ℝ :=
  Matrix.mulVec B (Fin.cons 0 (intCastVec z))

/-- Taking the coordinate quotient of a raw tail lift is multiplication by
the projected tail matrix. -/
theorem deleteProjection_rawTailLift {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin n → ℤ) :
    deleteProjection h (fun i ↦ B i 0) (rawTailLift B z) =
      Matrix.mulVec (projectedTail h B) (intCastVec z) := by
  funext i
  simp only [deleteProjection, rawTailLift, Matrix.mulVec, dotProduct,
    projectedTail]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The basis of `ℝ^n` whose columns are those of a nonsingular matrix. -/
noncomputable def matrixBasis {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.det ≠ 0) : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).map
    (D.toLinearEquiv' (D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hD)))

@[simp] theorem matrixBasis_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.det ≠ 0) (j : Fin n) :
    matrixBasis D hD j = fun i ↦ D i j := by
  ext i
  rw [matrixBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.mulVec D (Pi.single j 1) i = D i j
  simp [Matrix.mulVec]

/- ## Induction for the unit cube -/

theorem minkowskiSecondConstant_succ (n : ℕ) :
    minkowskiSecondConstant (n + 1) =
      (2 : ℝ) ^ n * minkowskiSecondConstant n := by
  unfold minkowskiSecondConstant
  have he : (n + 1) * ((n + 1) - 1) / 2 = n + n * (n - 1) / 2 := by
    rw [← Nat.choose_two_right, ← Nat.choose_two_right]
    simp [Nat.choose_succ_succ]
  rw [he, pow_add]

theorem exists_abs_apply_eq_norm {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∃ h, |x h| = ‖x‖ := by
  classical
  obtain ⟨h, -, hh⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    Finset.univ_nonempty
  refine ⟨h, le_antisymm (abs_apply_le_norm x h) ?_⟩
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg (x h))]
  intro i
  simpa only [Real.norm_eq_abs] using hh i (Finset.mem_univ i)

theorem realBox_smul_one_eq_const {n : ℕ} (s : ℝ) :
    realBox (s • (fun _ : Fin n ↦ (1 : ℝ))) = realBox (fun _ ↦ s) := by
  congr 1
  funext i
  simp

/-- The upper half of Minkowski's second theorem for a full lattice and the
unit coordinate cube.  The factor is `2^(n(n-1)/2)`. -/
theorem cube_has_successiveProductCertificate :
    ∀ {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ)),
      Nonempty (SuccessiveProductCertificate
        (span ℤ (Set.range b)).toAddSubgroup (fun _ ↦ 1)
        (minkowskiSecondConstant n * |(Matrix.of b).det|)) := by
  intro n
  induction n with
  | zero =>
      intro b
      refine ⟨{
        scale := fun i ↦ Fin.elim0 i
        point := fun i ↦ Fin.elim0 i
        scale_nonneg := fun i ↦ Fin.elim0 i
        point_mem := fun i ↦ Fin.elim0 i
        independent := linearIndependent_empty_type
        mem_scaledBox := fun i ↦ Fin.elim0 i
        product_le := ?_ }⟩
      simp [minkowskiSecondConstant]
  | succ n ih =>
      intro b
      classical
      let L : Submodule ℤ (Fin (n + 1) → ℝ) := span ℤ (Set.range b)
      obtain ⟨v, hvL, hv0, hvmin⟩ := exists_shortest_nonzero_of_basis b
      let vL : L := ⟨v, hvL⟩
      have hvL0 : vL ≠ 0 := by
        intro h
        apply hv0
        exact congrArg Subtype.val h
      have hμpos : ∀ x : L, x ≠ 0 → 0 < ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro x hx
        exact norm_pos_iff.mpr (by
          intro h
          apply hx
          exact Subtype.ext h)
      have hμhom : ∀ (c : ℤ), 0 < c → ∀ x : L,
          ‖((c • x : L) : Fin (n + 1) → ℝ)‖ =
            (c : ℝ) * ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro c hc x
        have hcast : (((c • x : L) : Fin (n + 1) → ℝ)) =
            (c : ℝ) • (x : Fin (n + 1) → ℝ) := by
          ext i
          simp
        rw [hcast]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos]
        exact_mod_cast hc
      have hμmin : ∀ x : L, x ≠ 0 →
          ‖(vL : Fin (n + 1) → ℝ)‖ ≤ ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro x hx
        exact hvmin x x.property (by
          intro h
          apply hx
          exact Subtype.ext h)
      obtain ⟨-, Bz, hBz0⟩ :=
        Erdos407.PrimitiveExtension.shortest_zspan_vector_primitive_and_extends
          (Nat.succ_pos n) b vL hvL0
          (fun x : L ↦ ‖(x : Fin (n + 1) → ℝ)‖) hμpos hμhom hμmin
      let b' : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) :=
        Bz.ofZLatticeBasis ℝ L
      have hb'0 : b' 0 = v := by
        rw [show b' 0 = ((Bz 0 : L) : Fin (n + 1) → ℝ) by
          exact Basis.ofZLatticeBasis_apply ℝ L Bz 0]
        exact congrArg Subtype.val (by simpa using hBz0)
      have hb'span : span ℤ (Set.range b') = L := by
        exact Bz.ofZLatticeBasis_span ℝ L
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (Matrix.of b')ᵀ
      have hMdet : M.det ≠ 0 := by
        have hbdet : (Pi.basisFun ℝ (Fin (n + 1))).det b' ≠ 0 :=
          (AlternatingMap.map_basis_ne_zero_iff b'
            (Pi.basisFun ℝ (Fin (n + 1))).det).mpr
              (Pi.basisFun ℝ (Fin (n + 1))).det_ne_zero
        rw [Pi.basisFun_det_apply] at hbdet
        simpa [M] using hbdet
      obtain ⟨h, hh⟩ := exists_abs_apply_eq_norm v
      have hvh : v h ≠ 0 := by
        intro hz
        have : ‖v‖ = 0 := by simpa [hz] using hh.symm
        exact hv0 (norm_eq_zero.mp this)
      have hMh0 : M h 0 ≠ 0 := by
        simpa [M, Matrix.of_apply, hb'0] using hvh
      let Q : Matrix (Fin n) (Fin n) ℝ := projectedTail h M
      have hQdet : Q.det ≠ 0 := projectedTail_det_ne_zero h M hMdet hMh0
      let qB : Basis (Fin n) ℝ (Fin n → ℝ) := projectedTailBasis h M hMdet hMh0
      obtain ⟨cq⟩ := ih qB
      have hQpoint : ∀ j, ∃ z : Fin n → ℤ,
          Matrix.mulVec Q (intCastVec z) = cq.point j := by
        intro j
        have hm := cq.point_mem j
        change cq.point j ∈ span ℤ (Set.range qB) at hm
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        obtain ⟨z, hz⟩ := hm
        refine ⟨z, ?_⟩
        rw [← hz]
        ext i
        simp [Q, qB, Matrix.mulVec, dotProduct, intCastVec, mul_comm]
      choose z hz using hQpoint
      let raw : Fin n → Fin (n + 1) → ℝ := fun j ↦ rawTailLift M (z j)
      let a : Fin n → ℤ := fun j ↦ -roundedCoefficient (raw j h / v h)
      let lift : Fin n → Fin (n + 1) → ℝ :=
        fun j ↦ raw j + (a j) • v
      let scale : Fin (n + 1) → ℝ := Fin.cons ‖v‖ (fun j ↦ 2 * cq.scale j)
      let point : Fin (n + 1) → Fin (n + 1) → ℝ := Fin.cons v lift
      have hraw_eq : ∀ j, raw j = ∑ k, (z j k) • b' k.succ := by
        intro j
        ext i
        simp [raw, rawTailLift, M, Matrix.mulVec, dotProduct, intCastVec,
          Fin.sum_univ_succ, mul_comm]
      have hrawL : ∀ j, raw j ∈ L := by
        intro j
        rw [hraw_eq]
        rw [← hb'span]
        apply sum_mem
        intro k hk
        exact smul_mem _ _ (subset_span (Set.mem_range_self k.succ))
      have hliftL : ∀ j, lift j ∈ L := by
        intro j
        change raw j + (a j) • v ∈ L
        exact add_mem (hrawL j) (smul_mem L (a j) hvL)
      have hcol0 : (fun i ↦ M i 0) = v := by
        funext i
        simp [M, Matrix.of_apply, hb'0]
      have hproj_raw : ∀ j, deleteProjection h v (raw j) = cq.point j := by
        intro j
        rw [← hcol0]
        rw [deleteProjection_rawTailLift]
        exact hz j
      have hproj_lift : ∀ j, deleteProjection h v (lift j) = cq.point j := by
        intro j
        change deleteProjection h v (raw j + (a j) • v) = cq.point j
        have hcast : (a j) • v = (a j : ℝ) • v := by
          ext i
          simp
        rw [hcast, deleteProjection_add_smul h v (raw j) (a j : ℝ) hvh]
        exact hproj_raw j
      have hqnorm : ∀ j, ‖cq.point j‖ ≤ cq.scale j := by
        intro j
        apply (mem_realBox_const_iff_norm_le (cq.scale_nonneg j) _).mp
        rw [← realBox_smul_one_eq_const]
        exact cq.mem_scaledBox j
      have ha : ∀ j, |raw j h / v h + (a j : ℝ)| ≤ (1 : ℝ) / 2 := by
        intro j
        simpa [a, sub_eq_add_neg] using
          abs_sub_roundedCoefficient_le_half (raw j h / v h)
      have hlift_upper : ∀ j, ‖lift j‖ ≤ cq.scale j + ‖v‖ / 2 := by
        intro j
        have hcast : (a j) • v = (a j : ℝ) • v := by
          ext i
          simp
        change ‖raw j + (a j) • v‖ ≤ cq.scale j + ‖v‖ / 2
        rw [hcast]
        exact reducedLift_apply_le h v (raw j) (cq.scale j) (a j : ℝ)
          hh hvh (ha j) ((congrArg norm (hproj_raw j)).le.trans (hqnorm j))
      have hlift0 : ∀ j, lift j ≠ 0 := by
        intro j hj
        apply cq.independent.ne_zero j
        rw [← hproj_lift j, hj]
        ext i
        simp [deleteProjection]
      have hshortlift : ∀ j, ‖v‖ ≤ ‖lift j‖ := by
        intro j
        exact hvmin (lift j) (hliftL j) (hlift0 j)
      have hliftnorm : ∀ j, ‖lift j‖ ≤ 2 * cq.scale j := by
        intro j
        have hu := hlift_upper j
        have hs := hshortlift j
        linarith
      have hind : LinearIndependent ℝ point := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hprojrel : ∑ j, g j.succ • cq.point j = 0 := by
          have hm := congrArg (deleteProjectionLinear h v) hg
          rw [map_sum] at hm
          rw [Fin.sum_univ_succ] at hm
          simp only [point, Fin.cons_zero, Fin.cons_succ] at hm
          rw [map_smul, deleteProjectionLinear_apply,
            deleteProjection_self h v hvh, smul_zero, zero_add] at hm
          simp only [map_smul, deleteProjectionLinear_apply, map_zero] at hm
          simp_rw [hproj_lift] at hm
          exact hm
        have htail : ∀ j : Fin n, g j.succ = 0 :=
          (Fintype.linearIndependent_iff.mp cq.independent) _ hprojrel
        refine Fin.cases ?_ htail i
        rw [Fin.sum_univ_succ] at hg
        simp only [point, Fin.cons_zero, Fin.cons_succ] at hg
        simp_rw [htail] at hg
        simp only [zero_smul, Finset.sum_const_zero, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv0
      have hqdet : |(Matrix.of qB).det| = |Q.det| := by
        have hmat : Matrix.of qB = Qᵀ := by
          ext i j
          simp [qB, Q, Matrix.of_apply, Matrix.col]
        rw [hmat, Matrix.det_transpose]
      have hMabs : |M.det| = |(Matrix.of b).det| := by
        have hchange := abs_det_zspan_basis_eq b Bz
        have hmat : Matrix.of (((↑) : L → (Fin (n + 1) → ℝ)) ∘ Bz) =
            Matrix.of b' := by
          ext i j
          simp [b', Matrix.of_apply]
        rw [hmat] at hchange
        simpa [M] using hchange
      have hfactor : |(Matrix.of b).det| = ‖v‖ * |Q.det| := by
        rw [← hMabs]
        have hd := abs_det_eq_abs_pivot_mul_abs_det_projectedTail h M hMh0
        have hentry : M h 0 = v h := congrFun hcol0 h
        rw [hentry, hh] at hd
        simpa [Q] using hd
      refine ⟨{
        scale := scale
        point := point
        scale_nonneg := ?_
        point_mem := ?_
        independent := hind
        mem_scaledBox := ?_
        product_le := ?_ }⟩
      · intro i
        refine Fin.cases (norm_nonneg v) (fun j ↦ ?_) i
        exact mul_nonneg (by norm_num) (cq.scale_nonneg j)
      · intro i
        refine Fin.cases hvL (fun j ↦ hliftL j) i
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [realBox_smul_one_eq_const]
          apply (mem_realBox_const_iff_norm_le (norm_nonneg v) v).mpr
          simp
        · have hm := (mem_realBox_const_iff_norm_le
              (mul_nonneg (by norm_num) (cq.scale_nonneg j)) (lift j)).mpr
              (hliftnorm j)
          rw [realBox_smul_one_eq_const]
          simpa [scale, point] using hm
      · have hcq : ∏ j, cq.scale j ≤ minkowskiSecondConstant n * |Q.det| := by
          simpa [hqdet] using cq.product_le
        calc
          ∏ i, scale i = ‖v‖ * ((2 : ℝ) ^ n * ∏ j, cq.scale j) := by
            simp [scale, Fin.prod_univ_succ, Finset.prod_mul_distrib,
              Finset.prod_const]
          _ ≤ ‖v‖ * ((2 : ℝ) ^ n *
              (minkowskiSecondConstant n * |Q.det|)) := by
            gcongr
          _ = minkowskiSecondConstant (n + 1) * |(Matrix.of b).det| := by
            rw [minkowskiSecondConstant_succ, hfactor]
            ring

end Erdos407.MinkowskiSecondBox

end Erdos407_MinkowskiSecondBoxGlue

/- # Short spanning sets from a covolume bound and a lower bound on lengths -/

namespace ShortLattice
open Module Submodule Erdos407.MinkowskiSecondBox
variable {m : ℕ}

noncomputable def radius (m : ℕ) (C δ : ℝ) : ℝ :=
  minkowskiSecondConstant m * C / δ^(m-1)

theorem short_basis (L : Submodule ℤ (Fin m → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin m) ℤ L) {C δ : ℝ} (hd : 0 < δ)
    (hc : |(Matrix.of (b.ofZLatticeBasis ℝ L)).det| ≤ C)
    (hs : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖) :
    ∃ u : Fin m → Fin m → ℝ, LinearIndependent ℝ u ∧
      (∀ i, u i ∈ L) ∧ ∀ i, ‖u i‖ ≤ radius m C δ := by
  obtain ⟨t⟩ := cube_has_successiveProductCertificate (b.ofZLatticeBasis ℝ L)
  have hm (i : Fin m) : t.point i ∈ L := by
    exact (b.ofZLatticeBasis_span ℝ L).le (t.point_mem i)
  have he (i : Fin m) : ‖t.point i‖ ≤ t.scale i := by
    rw [pi_norm_le_iff_of_nonneg (t.scale_nonneg i)]
    intro j
    rw [Real.norm_eq_abs,abs_le]
    have ht := t.mem_scaledBox i
    simpa using And.intro (ht.1 j) (ht.2 j)
  have hl (i : Fin m) : δ ≤ t.scale i :=
    (hs _ (hm i) (t.independent.ne_zero i)).trans (he i)
  refine ⟨t.point,t.independent,hm,fun i => (he i).trans ?_⟩
  apply (le_div_iff₀ (pow_pos hd (m-1))).mpr
  let s := Finset.univ.erase i
  have hpow : δ^(m-1) ≤ ∏ j ∈ s, t.scale j := by
    have hf := Finset.prod_le_prod (s := s) (fun _ _ => hd.le) (fun j _ => hl j)
    simpa [s] using hf
  calc
    _ ≤ t.scale i * ∏ j ∈ s, t.scale j := mul_le_mul_of_nonneg_left hpow (t.scale_nonneg _)
    _ = ∏ j, t.scale j := Finset.mul_prod_erase _ _ (Finset.mem_univ _)
    _ ≤ _ := t.product_le.trans (mul_le_mul_of_nonneg_left hc (by
      unfold minkowskiSecondConstant; positivity))

end ShortLattice

/- # The integral pairing on a lattice and its real determinant -/

namespace ShortLattice
open Matrix Module
variable {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)}

theorem discrete {δ : ℝ} (hd : 0 < δ) (hs : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖) :
    DiscreteTopology L := by
  refine discreteTopology_iff_isOpen_singleton_zero.mpr ⟨Metric.ball 0 δ,Metric.isOpen_ball,?_⟩
  ext x
  rw [Set.mem_preimage,Metric.mem_ball,dist_zero_right,Set.mem_singleton_iff]
  exact ⟨fun hx => Subtype.ext (by by_contra hn; exact hx.not_ge (hs x x.property hn)),
    fun hx => by rw [hx,Submodule.coe_zero,norm_zero]; exact hd⟩

noncomputable def form (w : ℕ) (τ : Equiv.Perm (Fin m)) (x y : Fin m → ℝ) :=
  (w : ℝ) * ∑ i, x i * y (τ i)

structure Pairing (L : Submodule ℤ (Fin m → ℝ)) (w N : ℕ) (τ : Equiv.Perm (Fin m)) : Prop where
  integral : ∀ x ∈ L, ∀ y ∈ L, ∃ a : ℤ, form w τ x y = a
  dual : ∀ a : ℤ, a ≠ 0 → ∀ x ∈ L, (∀ y ∈ L, ∃ k : ℤ, form w τ x y = (a : ℝ)*k) →
    ∃ u ∈ L, a • u = N • x

variable (w : ℕ) (τ : Equiv.Perm (Fin m))

theorem form_sum_left (s : Fin m → ℤ) (b : Fin m → Fin m → ℝ) (y : Fin m → ℝ) :
    form w τ (∑ j, s j • b j) y = ∑ j, (s j : ℝ) * form w τ (b j) y := by
  simp only [form,Finset.sum_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem form_sum_right (x : Fin m → ℝ) (s : Fin m → ℤ) (b : Fin m → Fin m → ℝ) :
    form w τ x (∑ j, s j • b j) = ∑ j, (s j : ℝ) * form w τ x (b j) := by
  simp only [form,Finset.sum_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem form_zsmul (a : ℤ) (x y : Fin m → ℝ) :
    form w τ (a • x) y = a * form w τ x y := by
  simp only [form,Pi.smul_apply,zsmul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gram_det (b : Fin m → Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ i j, form w τ (b i) (b j) = G i j) :
    |(G.det : ℝ)| = (w : ℝ)^m * |(Matrix.of b).det|^2 := by
  let A := Matrix.of b
  have he : (Int.castRingHom ℝ).mapMatrix G =
      (w : ℝ) • (A * (A.submatrix (Equiv.refl _) τ)ᵀ) := by
    ext i j
    exact (h i j).symm
  change |(Int.castRingHom ℝ) G.det| = _
  rw [RingHom.map_det,he,Matrix.det_smul,Fintype.card_fin,
    det_mul,det_transpose,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,
    abs_det_submatrix_equiv_equiv,sq]

end ShortLattice

/- # Integral rows of a scaled inverse Gram matrix -/

namespace ShortLattice
open Matrix Module
variable {m w N : ℕ} {L : Submodule ℤ (Fin m → ℝ)} {τ : Equiv.Perm (Fin m)}

theorem express (b : Basis (Fin m) ℤ L) (y : Fin m → ℝ) (hy : y ∈ L) :
    ∃ s : Fin m → ℤ, y = ∑ i, s i • (b i : Fin m → ℝ) := by
  let v : L := ⟨y,hy⟩
  refine ⟨b.repr v,?_⟩
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (b.sum_repr v).symm

theorem gram_product (b : Fin m → Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ i j, form w τ (b i) (b j) = G i j) (s : Fin m → ℤ) (j : Fin m) :
    form w τ (∑ k, s k • b k) (b j) = ((∑ k, s k * G k j : ℤ) : ℝ) := by
  simp only [form_sum_left,h,Int.cast_sum,Int.cast_mul]

theorem scaled_inverse (hp : Pairing L w N τ) (b : Basis (Fin m) ℤ L)
    (G : Matrix (Fin m) (Fin m) ℤ) (hd : G.det ≠ 0)
    (h : ∀ i j, form w τ (b i) (b j) = G i j) :
    ∃ C : Matrix (Fin m) (Fin m) ℤ, C * G = (N : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
  let a (i : Fin m) := (b i : Fin m → ℝ)
  have he (i : Fin m) : ∃ s : Fin m → ℤ, ∀ j, ∑ k, s k * G k j =
      (N : ℤ) * (1 : Matrix (Fin m) (Fin m) ℤ) i j := by
    let x := ∑ k, adjugate G i k • a k
    have hx : x ∈ L := L.sum_mem fun j _ => L.smul_mem _ (b j).property
    have hf (j : Fin m) :
        form w τ x (a j) = (G.det : ℝ) * ((1 : Matrix (Fin m) (Fin m) ℤ) i j : ℝ) := by
      unfold x
      rw [gram_product a G h]
      change ((adjugate G * G) i j : ℝ) = _
      rw [Matrix.adjugate_mul,Matrix.smul_apply,smul_eq_mul,Int.cast_mul]
    have ht (y : Fin m → ℝ) (hy : y ∈ L) : ∃ k : ℤ, form w τ x y = G.det * (k : ℝ) := by
      obtain ⟨s,hs⟩ := express b y hy
      change y = ∑ k, s k • a k at hs
      refine ⟨s i,?_⟩
      rw [hs,form_sum_right]
      simp [hf,Matrix.one_apply,mul_comm]
    obtain ⟨u,hu,he⟩ := hp.dual G.det hd x hx ht
    obtain ⟨s,hs⟩ := express b u hu
    refine ⟨s,fun j => ?_⟩
    apply Int.cast_injective (α := ℝ)
    apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hd : (G.det : ℝ) ≠ 0)
    rw [← gram_product a G h,← show u = ∑ k, s k • a k from hs,← form_zsmul,he,
      ← natCast_zsmul,form_zsmul,hf,Int.cast_mul]
    ring
  choose C hC using he
  exact ⟨Matrix.of C,Matrix.ext fun i j => hC i j⟩

end ShortLattice

/- # Uniform short vectors in lattices with bounded dual denominators -/

namespace ShortLattice
open Matrix Module
variable {m w N : ℕ} {L : Submodule ℤ (Fin m → ℝ)} {τ : Equiv.Perm (Fin m)}

theorem gram_bound (hp : Pairing L w N τ) (hw : 0 < w) (hn : 0 < N)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis (Fin m) ℤ L) :
    |(Matrix.of (b.ofZLatticeBasis ℝ L)).det| ≤ (N : ℝ)^m + 1 := by
  let f := b.ofZLatticeBasis ℝ L
  have hf : ∀ i, f i ∈ L := fun i => by simp [f]
  choose G hg using fun i j => hp.integral (f i) (hf i) (f j) (hf j)
  let M := Matrix.of G
  have hM : |(M.det : ℝ)| = (w : ℝ)^m * |(Matrix.of f).det|^2 := gram_det w τ f M hg
  have hne : (Matrix.of f).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp f.linearIndependent)).ne_zero
  have hd : M.det ≠ 0 := by
    have hp' : 0 < |(M.det : ℝ)| := by rw [hM]; positivity
    exact fun h => by simp [h] at hp'
  obtain ⟨C,hC⟩ := scaled_inverse hp b M hd (by simpa only [f,M,Matrix.of_apply,Basis.ofZLatticeBasis_apply] using hg)
  have hdv : M.det ∣ (N : ℤ)^m := by
    have he := congrArg Matrix.det hC
    rw [det_mul,Matrix.det_smul,Fintype.card_fin,det_one,mul_one] at he
    exact ⟨C.det,he.symm.trans (mul_comm _ _)⟩
  have hle := Int.natAbs_le_of_dvd_ne_zero hdv (pow_ne_zero _ (Int.natCast_ne_zero.mpr hn.ne'))
  have hR : |(M.det : ℝ)| ≤ (N : ℝ)^m := by
    simpa using (Nat.cast_le (α := ℝ)).mpr hle
  have h1 : 1 ≤ (w : ℝ)^m := one_le_pow₀ (by exact_mod_cast hw)
  have h2 := (le_mul_of_one_le_left (sq_nonneg |(Matrix.of f).det|) h1).trans (hM.symm.le.trans hR)
  change |(Matrix.of f).det| ≤ _
  nlinarith [sq_nonneg (|(Matrix.of f).det|-1)]

theorem of_pairing (hp : Pairing L w N τ) (hw : 0 < w) (hn : 0 < N)
    (hl : Submodule.span ℝ (L : Set (Fin m → ℝ)) = ⊤)
    {δ : ℝ} (hd : 0 < δ) (hs : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖) :
    ∃ u : Fin m → Fin m → ℝ, LinearIndependent ℝ u ∧
      (∀ i, u i ∈ L) ∧ ∀ i, ‖u i‖ ≤ radius m ((N : ℝ)^m + 1) δ := by
  let : DiscreteTopology L := discrete hd hs
  let : IsZLattice ℝ L := ⟨hl⟩
  exact short_basis L (IsZLattice.basis L) hd (gram_bound hp hw hn _) hs

end ShortLattice

/- # Sections of the set of conjugates compatible with complex conjugation -/

namespace CrossedMatrices
open NumberField
open scoped ComplexConjugate
variable {G A : Type} [Group G] [MulAction G A]

theorem paired_choice [Finite G] (a : A) (c : G) (hc : c*c = 1)
    (h : ∀ g : G, c • g • a = g • a → c = 1) :
    ∃ (r : ℕ) (t : Fin r → G) (τ : Equiv.Perm (Fin r)),
      Function.Involutive τ ∧ (∀ i, t (τ i) = c*t i) ∧
      Function.Injective (fun i => t i • a) ∧ ∀ g : G, ∃ i, t i • a = g • a := by
  classical
  let Z := Set.range (fun g : G => g • a)
  let r := Nat.card Z
  let e : Fin r ≃ Z := (Finite.equivFin Z).symm
  choose u hu using fun i => (e i).property
  have hi : Function.Injective (fun i => u i • a) := by
    intro i j he
    apply e.injective; apply Subtype.ext
    exact (hu i).symm.trans (he.trans (hu j))
  have he (g : G) : ∃ i, u i • a = g • a := by
    let b : Z := ⟨g • a,g,rfl⟩
    exact ⟨e.symm b,(hu _).trans (congrArg Subtype.val (e.apply_symm_apply b))⟩
  choose s hs using fun i => he (c*u i)
  have hs' (i : Fin r) : u (s i) • a = c • u i • a := by rw [hs,mul_smul]
  have h2 : Function.Involutive s := by
    intro i
    apply hi
    change u (s (s i)) • a = u i • a
    rw [hs',hs',← mul_smul,hc,one_smul]
  let t (i : Fin r) := if i ≤ s i then u i else c*u (s i)
  have ht (i : Fin r) : t i • a = u i • a := by
    unfold t
    split
    · rfl
    · rw [mul_smul,hs',← mul_smul,hc,one_smul]
  refine ⟨r,t,⟨s,s,h2,h2⟩,h2,?_,fun i j h => hi ((ht i).symm.trans (h.trans (ht j))),?_⟩
  · intro i
    change t (s i) = _
    rcases lt_trichotomy i (s i) with he|he|he
    · simp [t,h2 i,he.le,he.not_ge]
    · have h1 := h (u i) ((hs' i).symm.trans (congrArg (fun k => u k • a) he.symm))
      rw [h1,one_mul,← he]
    · simp [t,h2 i,he.le,he.not_ge,← mul_assoc,hc]
  · intro g
    obtain ⟨i,hg⟩ := he g
    exact ⟨i,(ht i).trans hg⟩

theorem split_bijective (a : A) {T : Type} (t : T → G)
    (hi : Function.Injective (fun i => t i • a)) (he : ∀ g : G, ∃ i, t i • a = g • a) :
    Function.Bijective (fun b : T × MulAction.stabilizer G a => t b.1 * b.2.val) := by
  have hh (i : T) (g : MulAction.stabilizer G a) : (t i * g.val) • a = t i • a := by
    rw [mul_smul,show g.val • a = a from g.property]
  constructor
  · rintro ⟨i,g⟩ ⟨j,f⟩ h
    change t i * g.val = t j * f.val at h
    have hij := hi ((hh i g).symm.trans ((congrArg (fun x => x • a) h).trans (hh j f)))
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro g
    obtain ⟨i,hg⟩ := he g
    have hm : (t i)⁻¹*g ∈ MulAction.stabilizer G a := by
      rw [MulAction.mem_stabilizer_iff,mul_smul,← hg,inv_smul_smul]
    exact ⟨(i,⟨_,hm⟩),mul_inv_cancel_left _ _⟩

end CrossedMatrices

/- # Archimedean coordinates indexed by a paired transversal -/

namespace CrossedMatrices
open NumberField PrimeLift
open scoped ComplexConjugate
variable {E I : Type} [Field E] [NumberField E] {H : Subgroup Gal(E/ℚ)}
    {e : E →+* ℂ} {r : ℕ}

structure Arch (H : Subgroup Gal(E/ℚ)) (e : E →+* ℂ) (r : ℕ) where
  t : Fin r → Gal(E/ℚ)
  τ : Equiv.Perm (Fin r)
  inv : Function.Involutive τ
  pair : ∀ j x, e (t (τ j) x) = conj (e (t j x))
  split : Function.Bijective (fun a : Fin r × H => t a.1 * a.2.val)

theorem arch_exists {p : ℕ} [NeZero p] {z : E} (hz : IsPrimitiveRoot z p)
    (c : Gal(E/ℚ)) (hc : ∀ x, e (c x) = conj (e x)) (hm : c z = z → c = 1) :
    ∃ r, Nonempty (Arch (Layer.cycloFix z) e r) := by
  have h2 : c*c = 1 := by
    ext x
    apply e.injective
    change e (c (c x)) = e x
    rw [hc,hc,starRingEnd_self_apply]
  have hf (g : Gal(E/ℚ)) (h : c • g • z = g • z) : c = 1 := by
    obtain ⟨i,_,hi⟩ := (hz.map_of_injective g.injective).eq_pow_of_pow_eq_one hz.pow_eq_one
    apply hm
    rw [← hi,map_pow,show c (g z) = g z from h]
  obtain ⟨r,t,τ,ht,hp,hi,he⟩ := paired_choice z c h2 hf
  refine ⟨r,⟨t,τ,ht,fun j x => ?_,split_bijective z t hi he⟩⟩
  rw [hp]; exact hc _

namespace Arch
variable (W : Arch H e r)
noncomputable def parts : Fin r × H ≃ Gal(E/ℚ) := Equiv.ofBijective _ W.split

include W in
theorem width : r * Nat.card H = Nat.card Gal(E/ℚ) := by
  rw [← Nat.card_congr W.parts,Nat.card_prod,Nat.card_fin]

include W in
theorem width_le : r ≤ Nat.card Gal(E/ℚ) := by
  rw [← W.width]; exact Nat.le_mul_of_pos_right _ Nat.card_pos

noncomputable def complexCoord (X : Matrix I I E) (a : Fin r × I × I) : ℂ :=
  e (W.t a.1 (X a.2.1 a.2.2))

def twist (I : Type) : Equiv.Perm (Fin r × I × I) := W.τ.prodCongr (Equiv.refl _)

def flip (I : Type) : Equiv.Perm (Fin r × I × I) := W.τ.prodCongr (Equiv.prodComm _ _)

theorem twist_inv : Function.Involutive (W.twist I) :=
  fun ⟨j,_⟩ => Prod.ext (W.inv j) rfl

theorem conjugate (X : Matrix I I E) (a : Fin r × I × I) :
    W.complexCoord X (W.twist I a) = conj (W.complexCoord X a) := W.pair _ _

noncomputable def realCoord : Matrix I I E →+ (Fin r × I × I → ℝ) where
  toFun X a := (W.complexCoord X a).re + (W.complexCoord X a).im
  map_zero' := by ext; simp [complexCoord]
  map_add' := fun X Y => by ext; simp [complexCoord]; ring

theorem real_apply (X : Matrix I I E) (a : Fin r × I × I) :
    W.realCoord X a = (W.complexCoord X a).re + (W.complexCoord X a).im := rfl

end Arch
end CrossedMatrices

/- # Recovering a full real span from a paired complex family -/

namespace CrossedMatrices
open scoped ComplexConjugate
variable {I A : Type}

noncomputable def mixed (s : Equiv.Perm I) (z : I → ℂ) (i : I) :=
  ((1 - Complex.I) * z i + (1 + Complex.I) * z (s i)) / 2

theorem mixed_real (s : Equiv.Perm I) (z : I → ℂ) (h : ∀ i, z (s i) = conj (z i)) (i : I) :
    mixed s z i = ((z i).re + (z i).im : ℝ) := by
  rw [mixed,h]
  apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring

theorem mixed_surjective (s : Equiv.Perm I) (hs : Function.Involutive s) :
    Function.Surjective (mixed s) := by
  intro z
  refine ⟨mixed s (z ∘ s),?_⟩
  ext1 i
  simp only [mixed,Function.comp_apply,hs i]
  linear_combination (norm := ring) ((z (s i) - z i)/2) * Complex.I_sq

theorem real_of_complex (s : Equiv.Perm I) (hs : Function.Involutive s)
    (z : A → I → ℂ) (hp : ∀ a i, z a (s i) = conj (z a i))
    (hz : Submodule.span ℂ (Set.range z) = ⊤) :
    Submodule.span ℝ (Set.range (fun a i => (z a i).re + (z a i).im)) = ⊤ := by
  let L := Submodule.span ℝ (Set.range (fun a i => (z a i).re + (z a i).im))
  let W : Submodule ℂ (I → ℂ) := {
    carrier := {x | ∀ a : ℂ, (fun i => (a * mixed s x i).re) ∈ L}
    zero_mem' := fun a => by simp [mixed]; exact L.zero_mem
    add_mem' := fun {x y} hx hy a => by
      convert L.add_mem (hx a) (hy a) using 1
      funext i
      rw [Pi.add_apply,← Complex.add_re]; congr 1
      simp only [mixed,Pi.add_apply]; ring
    smul_mem' := fun a x hx b => by
      convert hx (b*a) using 1
      funext i
      congr 1
      simp only [mixed,Pi.smul_apply,smul_eq_mul]; ring }
  have he : W = ⊤ := by
    apply top_unique
    rw [← hz,Submodule.span_le]
    rintro _ ⟨a,rfl⟩ b
    have hv : (fun i => (z a i).re + (z a i).im) ∈ L := Submodule.subset_span ⟨a,rfl⟩
    convert L.smul_mem b.re hv using 1
    ext i
    rw [mixed_real s _ (hp a)]; simp
  apply top_unique
  intro x _
  obtain ⟨v,hv⟩ := mixed_surjective s hs (fun i => (x i : ℂ))
  have h : v ∈ W := he.symm ▸ Submodule.mem_top
  have h' := h 1
  simp only [one_mul,hv,Complex.ofReal_re] at h'
  exact h'

end CrossedMatrices

/- # Full real rank of the embedded order -/

namespace CrossedMatrices.Arch
open NumberField Matrix
variable {E I : Type} [Field E] [NumberField E] {H : Subgroup Gal(E/ℚ)}
    {e : E →+* ℂ} {r : ℕ} (W : Arch H e r)

noncomputable def weight (a : Fin r × H) : E →* ℂ :=
  e.toMonoidHom.comp (W.parts a).toAlgHom.toMonoidHom

theorem weight_injective : Function.Injective W.weight := by
  intro a b h
  apply W.parts.injective
  ext x
  exact e.injective (DFunLike.congr_fun h x)

variable [Fintype I] [DecidableEq I] {c : Multiplier H E} {R : Projective c I}
    {O : Subring (Matrix I I E)} {N : ℕ}
noncomputable def complexSpan (O : Subring (Matrix I I E)) :=
  Submodule.span ℂ (Set.range fun x : O => W.complexCoord x.val)

theorem mem_complexSpan (hO : OrderData R N O) {X : Matrix I I E} (hX : R.Fixed X) :
    W.complexCoord X ∈ W.complexSpan O := by
  obtain ⟨n,hn,h⟩ := hO.full X hX
  have hh : W.complexCoord (n • X) ∈ W.complexSpan O :=
    Submodule.subset_span ⟨⟨_,h⟩,rfl⟩
  have he : W.complexCoord (n • X) = (n : ℂ) • W.complexCoord X := by
    ext1 i
    simp [complexCoord,zsmul_eq_mul]
  rw [he] at hh
  exact (W.complexSpan O).smul_mem_iff (Int.cast_ne_zero.mpr hn) |>.mp hh

theorem average_fixed [Fintype H] (R : Projective c I) (X : Matrix I I E) :
    R.Fixed (∑ g : H, R.act g X) := by
  refine (R.fixed_iff _).mpr fun g => ?_
  change R.entry g _ = _
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun j => (R.act_comp g j X).symm

theorem complex_full (hO : OrderData R N O) : W.complexSpan O = ⊤ := by
  classical
  let : Fintype H := Fintype.ofFinite _
  have hh (u : Fin r × I × I) : Pi.single u (1 : ℂ) ∈ W.complexSpan O := by
    let X : Matrix I I E := Matrix.single u.2.1 u.2.2 1
    let v (a : Fin r × H) (i : Fin r × I × I) :=
      if a.1 = i.1 then W.complexCoord (R.act a.2 X) i else 0
    have he : v (u.1,1) = Pi.single u 1 := by
      ext1 i
      simp only [v,Projective.act_id,complexCoord,X,Matrix.single_apply,Pi.single_apply,
        Prod.ext_iff]
      split_ifs <;> simp <;> grind
    rw [← he]
    apply separate_one _ _ W.weight_injective v
    intro a
    have heq : ∑ i, W.weight i a • v i = W.complexCoord (∑ g : H, R.act g (a • X)) := by
      ext1 j
      rw [Fintype.sum_prod_type,Finset.sum_apply,Finset.sum_eq_single j.1]
      · simp only [Finset.sum_apply,Pi.smul_apply,v,if_true,complexCoord,Matrix.sum_apply,
          map_sum,R.act_smul,Matrix.smul_apply,smul_eq_mul,map_mul]
        exact Finset.sum_congr rfl fun g _ => rfl
      · intro i _ hi; simp [v,hi]
      · simp
    rw [heq]
    exact W.mem_complexSpan hO (average_fixed _ _)
  apply top_unique
  rw [← (Pi.basisFun ℂ (Fin r × I × I)).span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  exact hh i

theorem real_full (hO : OrderData R N O) :
    Submodule.span ℝ (Set.range fun x : O => W.realCoord x.val) = ⊤ :=
  real_of_complex _ W.twist_inv (fun x : O => W.complexCoord x.val)
    (fun _ => W.conjugate _) (W.complex_full hO)

end CrossedMatrices.Arch

/- # The trace form as a real pairing with a permutation -/

namespace CrossedMatrices
open NumberField Matrix
open scoped ComplexConjugate

theorem re_pair {J : Type} [Fintype J] (s : Equiv.Perm J) (z w : J → ℂ)
    (hz : ∀ i, z (s i) = conj (z i)) (hw : ∀ i, w (s i) = conj (w i)) :
    (∑ i, z i * w i).re =
      ∑ i, ((z i).re + (z i).im) * ((w (s i)).re + (w (s i)).im) := by
  let a (i : J) := ((z i).re + (z i).im) * ((w i).re - (w i).im)
  have he : ∑ i, (a i + a (s i)) = ∑ i, 2 * (z i * w i).re := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [a,hz,hw,Complex.conj_re,Complex.conj_im,Complex.mul_re]
    ring
  rw [Finset.sum_add_distrib,Equiv.sum_comp s a,← Finset.mul_sum] at he
  simp only [a] at he
  simp only [Complex.re_sum,hw,Complex.conj_re,Complex.conj_im,← sub_eq_add_neg]
  linarith

namespace Arch
variable {E I : Type} [Field E] [NumberField E] {H : Subgroup Gal(E/ℚ)}
    {e : E →+* ℂ} {r : ℕ} (W : Arch H e r)

theorem sum_fixed {x : E} (h : ∀ g : H, g • x = x) :
    e (fieldSum x) = (Nat.card H : ℂ) * ∑ i, e (W.t i x) := by
  classical
  let : Fintype H := Fintype.ofFinite _
  have hh (i : Fin r) (g : H) : W.parts (i,g) • x = W.t i x := by
    change (W.t i * g.val) • x = _
    rw [mul_smul,show g.val • x = x from h g]; rfl
  rw [fieldSum_formula,← Equiv.sum_comp W.parts (fun g => g • x),Fintype.sum_prod_type]
  simp only [hh,Finset.sum_const,Finset.card_univ,map_sum,map_mul,map_natCast,nsmul_eq_mul,
    Nat.card_eq_fintype_card,Finset.mul_sum]

variable [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
theorem product_formula (X Y : Matrix I I E) :
    ∑ j, e (W.t j (X*Y).trace) =
      ∑ a : Fin r × I × I, W.complexCoord X a * W.complexCoord Y (a.1,a.2.2,a.2.1) := by
  simp only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    map_sum,map_mul,complexCoord]

theorem field_pair {c : Multiplier H E} (R : Projective c I) (X Y : Matrix I I E)
    (hx : R.Fixed X) (hy : R.Fixed Y) :
    (e (fieldSum (X*Y).trace)).re =
      (Nat.card H : ℝ) * ∑ i, W.realCoord X i * W.realCoord Y (W.flip I i) := by
  have hw (i : Fin r × I × I) :
      W.complexCoord Y ((W.twist I i).1,(W.twist I i).2.2,(W.twist I i).2.1) =
        conj (W.complexCoord Y (i.1,i.2.2,i.2.1)) := W.pair _ _
  rw [W.sum_fixed (R.fixed_trace (R.fixedRing.mul_mem hx hy)),W.product_formula,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    re_pair (W.twist I) _ _ (W.conjugate X) hw]
  rfl

end Arch
end CrossedMatrices

/- # Integer trace tests after real embedding -/

namespace CrossedMatrices
open NumberField Matrix
variable {E I : Type} [Field E] [NumberField E]

omit [NumberField E] in
theorem whole_of_int (a : ℤ) : (a : E) ∈ whole E := ⟨a,map_intCast _ _⟩

theorem trace_int_iff [IsGalois ℚ E] (e : E →+* ℂ) (x : E) :
    fieldSum x ∈ whole E ↔ ∃ a : ℤ, (e (fieldSum x)).re = a := by
  rw [fieldSum_eq]
  generalize Algebra.trace ℚ E x = r
  have he : (e (algebraMap ℚ E r)).re = (r : ℝ) := by
    rw [show algebraMap ℚ E r = (r : E) by simp,map_ratCast,Complex.ratCast_re]
  rw [he]
  constructor
  · rintro ⟨a,ha⟩
    have hi : IsIntegral ℤ r := IsIntegral.tower_bot (algebraMap ℚ E).injective
      (by rw [← ha]; exact a.property)
    obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    exact ⟨b,by rw [← hb]; simp⟩
  · rintro ⟨a,ha⟩
    have h' : r = a := by exact_mod_cast ha
    rw [h',map_intCast]; exact whole_of_int _

theorem whole_act (g : Gal(E/ℚ)) {x : E} (h : x ∈ whole E) : g • x ∈ whole E := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,smul_embed g a⟩

theorem sum_whole {x : E} (h : x ∈ whole E) : fieldSum x ∈ whole E :=
  (whole E).sum_mem fun g _ => whole_act g h

variable [Fintype I] [DecidableEq I] {H : Subgroup Gal(E/ℚ)}
    {c : Multiplier H E} {R : Projective c I}

theorem Projective.divide_fixed (a : ℤ) (ha : a ≠ 0) {X : Matrix I I E} (hx : R.Fixed X) :
    ∃ Y, R.Fixed Y ∧ a • Y = X := by
  refine ⟨(a : E)⁻¹ • X,(R.fixed_iff _).mpr (fun g => ?_),?_⟩
  · have he : g • (a : E)⁻¹ = (a : E)⁻¹ := by change g.val (a : E)⁻¹ = _; simp
    rw [R.act_smul,he,(R.fixed_iff X).mp hx]
  · ext i j
    simp only [Matrix.smul_apply,zsmul_eq_mul,smul_eq_mul]
    exact mul_inv_cancel_left₀ (Int.cast_ne_zero.mpr ha) _

omit [DecidableEq I] in
theorem trace_integral_if [IsGalois ℚ E] (e : E →+* ℂ) (a : ℤ) (ha : a ≠ 0)
    (X Y : Matrix I I E) (k : ℤ)
    (h : (e (fieldSum (a • X * Y).trace)).re = (a : ℝ) * k) :
    fieldSum (X*Y).trace ∈ whole E := by
  rw [trace_int_iff e]
  refine ⟨k,mul_left_cancel₀ (Int.cast_ne_zero.mpr ha : (a : ℝ) ≠ 0) ?_⟩
  rw [← h,Matrix.smul_mul,Matrix.trace_smul,map_zsmul,map_zsmul,zsmul_eq_mul,
    Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]

end CrossedMatrices

/- # The trace-dual denominator passes to the real lattice -/

namespace CrossedMatrices.Arch
open NumberField Matrix ShortLattice
variable {E I : Type} [Field E] [NumberField E] {H : Subgroup Gal(E/ℚ)}
    {e : E →+* ℂ} {r m : ℕ} (W : Arch H e r) (b : Fin m ≃ Fin r × I × I)

noncomputable def coord : Matrix I I E →+ (Fin m → ℝ) where
  toFun X := W.realCoord X ∘ b
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

variable [Fintype I] [DecidableEq I] {c : Multiplier H E} {R : Projective c I}
    {O : Subring (Matrix I I E)} {N : ℕ}

noncomputable def lattice (O : Subring (Matrix I I E)) : Submodule ℤ (Fin m → ℝ) where
  carrier := {x | ∃ X ∈ O, W.coord b X = x}
  zero_mem' := ⟨0,O.zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    exact ⟨X+Y,O.add_mem hX hY,map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨X,hX,rfl⟩
    exact ⟨a • X,O.zsmul_mem hX a,map_zsmul _ _ _⟩

theorem spans (hO : OrderData R N O) :
    Submodule.span ℝ (W.lattice b O : Set (Fin m → ℝ)) = ⊤ := by
  let f : (Fin r × I × I → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x => x ∘ b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Surjective f :=
    fun x => ⟨x ∘ b.symm,funext fun i => congrArg x (b.symm_apply_apply i)⟩
  have he : (W.lattice b O : Set (Fin m → ℝ)) = f '' (Set.range fun x : O => W.realCoord x.val) := by
    ext x; constructor
    · rintro ⟨X,hX,rfl⟩
      exact ⟨_,⟨⟨X,hX⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨X,rfl⟩,rfl⟩
      exact ⟨_,X.property,rfl⟩
  rw [he,← Submodule.map_span,W.real_full hO,Submodule.map_top,LinearMap.range_eq_top.mpr hj]

def swap : Equiv.Perm (Fin m) := b.trans ((W.flip I).trans b.symm)

theorem coord_pair {X Y : Matrix I I E} (hx : R.Fixed X) (hy : R.Fixed Y) :
    form (Nat.card H) (W.swap b) (W.coord b X) (W.coord b Y) =
      (e (fieldSum (X*Y).trace)).re := by
  rw [W.field_pair R _ _ hx hy,form,← Equiv.sum_comp b
    (fun i => W.realCoord X i * W.realCoord Y (W.flip I i))]
  simp only [coord,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Function.comp_apply,swap,
    Equiv.trans_apply,Equiv.apply_symm_apply]

theorem pairing [IsGalois ℚ E] (hO : OrderData R N O) :
    Pairing (W.lattice b O) (Nat.card H) N (W.swap b) := by
  constructor
  · rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
    rw [W.coord_pair b (hO.fixed _ hX) (hO.fixed _ hY)]
    exact (trace_int_iff e _).mp (sum_whole (hO.integral _ (O.mul_mem hX hY)))
  · rintro a ha _ ⟨X,hX,rfl⟩ h
    obtain ⟨T,hT,he⟩ := Projective.divide_fixed a ha (hO.fixed _ hX)
    have ht : inDual O T := by
      intro Y hY
      obtain ⟨k,hk⟩ := h (W.coord b Y) ⟨Y,hY,rfl⟩
      rw [W.coord_pair b (hO.fixed _ hX) (hO.fixed _ hY),← he] at hk
      exact trace_integral_if e a ha T Y k hk
    refine ⟨W.coord b (N • T),⟨_,hO.dual T hT ht,rfl⟩,?_⟩
    rw [map_nsmul,smul_comm,← map_zsmul,he]

end CrossedMatrices.Arch

/- # A nonzero order element has nonzero integral determinant -/

namespace CrossedMatrices
open NumberField Matrix
variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]
    {H : Subgroup Gal(E/ℚ)} {c : Multiplier H E}

theorem matrix_det {v : Place E} {X : Matrix I I E} (h : X ∈ matrixRing v) :
    X.det ∈ localRing v := by
  rw [Matrix.det_apply]
  refine (localRing v).sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact (localRing v).zsmul_mem ((localRing v).prod_mem fun i _ => h (σ i) i) _

omit [NumberField E] in
theorem chart_det (B : Frame I E) (X : Matrix I I E) : (chart B X).det = X.det := by
  rw [chart_apply,det_mul,det_mul,mul_right_comm,← det_mul,Units.inv_mul,det_one,one_mul]

theorem Projective.fixed_det (R : Projective c I) {X : Matrix I I E} (hx : R.Fixed X)
    (g : H) : g.val X.det = X.det := by
  have he := congrArg Matrix.det (hx g)
  rw [det_mul,det_mul,mul_comm X.det] at he
  have hh := mul_left_cancel₀ (R.unit_det g).ne_zero he
  exact (g.val.toAlgHom.toRingHom.map_det X).trans hh

theorem framed_det {v : Place E} {B : Frame I E} {X : Matrix I I E} (hX : X ∈ framed v B) :
    X.det ∈ localRing v := by
  rw [← chart_det B X]
  exact matrix_det ((framed_mem v B X).mp hX)

set_option maxHeartbeats 550000 in
theorem Projective.order_det (R : Projective c I) {S : Set (Place E)} (hs : Represents H S)
    {B : Place E → Frame I E} {X : Matrix I I E} (hX : X ∈ R.order S B) : X.det ∈ whole E := by
  rw [local_global]
  intro v
  obtain ⟨g,hg⟩ := hs.cover v
  have ht := framed_det (v := pull v g.val) (B := B (pull v g.val)) (X := X) (hX.2 _ hg)
  have hs' := (local_pull v g.val X.det).mpr ht
  change g.val X.det ∈ localRing v at hs'
  rwa [R.fixed_det (X := X) hX.1 g] at hs'

theorem Projective.full_order (R : Projective c I) {d : ℕ}
    (hd : Nat.card Gal(E/ℚ) ≤ d) (hc : R.Controlled d) :
    ∃ O, OrderData R (level d) O ∧ ∀ X ∈ O, X.det ∈ whole E := by
  obtain ⟨B,hb,h⟩ := R.frames hc
  obtain ⟨S,hs⟩ := representatives H
  refine ⟨R.order S B,⟨fun _ hX => hX.1,fun _ => R.order_full S hb,
    fun _ hX => R.order_trace hs hX,?_⟩,fun _ hX => R.order_det hs hX⟩
  exact fun _ => R.bound_dual hd hs hb (fun v => (h v).1) (fun v => (h v).2)

end CrossedMatrices

/- # Nonzero algebraic integers cannot be small at every embedding -/

namespace CrossedMatrices
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

theorem norm_integer {x : E} (h : x ∈ whole E) :
    ∃ a : ℤ, ∏ g : Gal(E/ℚ), g x = (a : E) := by
  have hp : (∏ g : Gal(E/ℚ), g x) ∈ whole E := (whole E).prod_mem fun g _ => whole_act g h
  rw [← Algebra.norm_eq_prod_automorphisms (K := ℚ)] at hp ⊢
  obtain ⟨y,hy⟩ := hp
  have hi : IsIntegral ℤ (Algebra.norm ℚ x) := IsIntegral.tower_bot
    (algebraMap ℚ E).injective (by rw [← hy]; exact y.property)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨a,by rw [← ha]; simp⟩

theorem large_conjugate (e : E →+* ℂ) {x : E} (h : x ∈ whole E) (hn : x ≠ 0) :
    ∃ g : Gal(E/ℚ), 1 ≤ ‖e (g x)‖ := by
  obtain ⟨a,ha⟩ := norm_integer h
  have hh (g : Gal(E/ℚ)) : e (g x) ≠ 0 := by simp [hn]
  have he : ∏ g : Gal(E/ℚ), e (g x) = (a : ℂ) := by rw [← map_prod,ha,map_intCast]
  have hne : a ≠ 0 := by
    intro h'
    have h0 : ∏ g : Gal(E/ℚ), e (g x) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun g _ => hh g)
    apply h0
    rw [he,h',Int.cast_zero]
  by_contra! hl
  have hs := Finset.prod_lt_prod_of_nonempty (s := Finset.univ) (g := fun _ => (1 : ℝ))
    (fun i _ => norm_pos_iff.mpr (hh i)) (fun i _ => hl i) Finset.univ_nonempty
  rw [← norm_prod,he,Complex.norm_intCast,Finset.prod_const_one] at hs
  exact (show (1 : ℝ) ≤ |(a : ℝ)| by exact_mod_cast (Int.one_le_abs hne)).not_gt hs

end CrossedMatrices

/- # A lower bound on the length of every nonzero element -/

namespace CrossedMatrices
open NumberField Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

theorem det_small (M : Matrix I I ℂ) {C : ℝ} (h : ∀ i j, ‖M i j‖ ≤ C) :
    ‖M.det‖ ≤ (Fintype.card I).factorial * C^(Fintype.card I) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hm (σ : Equiv.Perm I) : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ C^(Fintype.card I) := by
    rw [norm_units_zsmul,norm_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (M (σ i) i))
      (fun i _ => h (σ i) i)
  simpa [Fintype.card_perm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)

noncomputable def minLength (n : ℕ) : ℝ := 1 / (2 * n.factorial : ℝ)

theorem minLength_pos (n : ℕ) : 0 < minLength n := by
  have := Nat.factorial_pos n
  unfold minLength; positivity

theorem minLength_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x)
    (h : 1 ≤ (n.factorial : ℝ) * (2*x)^n) : minLength n ≤ x := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [minLength,div_le_iff₀ (by linarith)]
  by_cases h1 : 2*x ≤ 1
  · have hh := mul_le_mul_of_nonneg_left (pow_le_of_le_one (by linarith) h1 hn.ne')
      (show (0 : ℝ) ≤ n.factorial by linarith)
    nlinarith
  · nlinarith

namespace Arch
variable {E : Type} [Field E] [NumberField E] {H : Subgroup Gal(E/ℚ)}
    {e : E →+* ℂ} {r m : ℕ} (W : Arch H e r) (b : Fin m ≃ Fin r × I × I)

omit [Fintype I] [DecidableEq I] in
theorem coord_bound (X : Matrix I I E) (a : Fin r × I × I) :
    ‖W.complexCoord X a‖ ≤ 2 * ‖W.coord b X‖ := by
  have he (i : Fin r × I × I) : |W.realCoord X i| ≤ ‖W.coord b X‖ := by
    have h := norm_le_pi_norm (W.coord b X) (b.symm i)
    change ‖W.realCoord X (b (b.symm i))‖ ≤ _ at h
    rwa [b.apply_symm_apply,Real.norm_eq_abs] at h
  have h1 := he a
  have h2 := he (W.twist I a)
  rw [real_apply,abs_le] at h1
  rw [real_apply,conjugate,Complex.conj_re,Complex.conj_im,abs_le] at h2
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  exact add_le_add (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))

theorem large_det [IsGalois ℚ E] {c : Multiplier H E} (R : Projective c I)
    (hn : 0 < Fintype.card I) {X : Matrix I I E} (hx : R.Fixed X)
    (h0 : IsUnit X) (hi : X.det ∈ whole E) : minLength (Fintype.card I) ≤ ‖W.coord b X‖ := by
  obtain ⟨g,hg⟩ := large_conjugate e hi ((Matrix.isUnit_iff_isUnit_det _).mp h0).ne_zero
  obtain ⟨⟨j,u⟩,rfl⟩ := W.split.surjective g
  change 1 ≤ ‖e (W.t j (u.val X.det))‖ at hg
  rw [R.fixed_det hx u] at hg
  let f := e.comp (W.t j).toAlgHom.toRingHom
  have h : 1 ≤ ‖(f.mapMatrix X).det‖ := by rw [← RingHom.map_det]; exact hg
  exact minLength_le hn (norm_nonneg _) (h.trans (det_small _ (fun i k =>
    W.coord_bound b X (j,i,k))))

end Arch
end CrossedMatrices

/- # Short elements contain a multiple of every lattice element in their span -/

namespace ShortLattice
open Module Submodule MeasureTheory
variable {m w N : ℕ} {L : Submodule ℤ (Fin m → ℝ)} {τ : Equiv.Perm (Fin m)}

theorem multiples [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin m) ℝ (Fin m → ℝ)) (hb : ∀ i, b i ∈ L) :
    ∃ q : ℕ, 0 < q ∧ ∀ x ∈ L, q • x ∈ span ℤ (Set.range b) := by
  let A := span ℤ (Set.range b)
  have h : A ≤ L := span_le.mpr (Set.range_subset_iff.mpr hb)
  let q := A.toAddSubgroup.relIndex L.toAddSubgroup
  refine ⟨q,Nat.pos_of_ne_zero ?_,fun x hx => ?_⟩
  · have he : (q : ℝ) ≠ 0 := by
      rw [show (q : ℝ) = _ from (ZLattice.covolume_div_covolume_eq_relIndex A L h).symm]
      exact div_ne_zero (ZLattice.covolume_ne_zero A volume) (ZLattice.covolume_ne_zero L volume)
    exact Nat.cast_ne_zero.mp he
  · exact (A.toAddSubgroup.addSubgroupOf L.toAddSubgroup).nsmul_index_mem ⟨x,hx⟩

theorem short_generators [NeZero m] (hp : Pairing L w N τ) (hw : 0 < w) (hn : 0 < N)
    (hl : Submodule.span ℝ (L : Set (Fin m → ℝ)) = ⊤)
    {δ : ℝ} (hd : 0 < δ) (hs : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖) :
    ∃ q : ℕ, 0 < q ∧ ∀ x ∈ L, q • x ∈
      span ℤ {y ∈ L | ‖y‖ ≤ radius m ((N : ℝ)^m + 1) δ} := by
  obtain ⟨u,hu,hm,hb⟩ := of_pairing hp hw hn hl hd hs
  let : DiscreteTopology L := discrete hd hs
  let : IsZLattice ℝ L := ⟨hl⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hu (by simp)
  have he : ⇑b = u := by simp [b]
  obtain ⟨q,hq,h⟩ := multiples (L := L) b (by rw [he]; exact hm)
  refine ⟨q,hq,fun x hx => span_mono ?_ (h x hx)⟩
  rw [he]
  exact Set.range_subset_iff.mpr fun i => ⟨hm i,hb i⟩

end ShortLattice

/- # Short matrices spanning the entire matrix algebra -/

namespace CrossedMatrices
open NumberField Matrix ShortLattice
variable {E I : Type} [Field E] [NumberField E] {H : Subgroup Gal(E/ℚ)}
    {e : E →+* ℂ} {r m : ℕ}

noncomputable def sizeBound (n m N : ℕ) := radius m ((N : ℝ)^m + 1) (minLength n)

namespace Arch
variable (W : Arch H e r) (b : Fin m ≃ Fin r × I × I)

theorem coord_injective : Function.Injective (W.coord b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  let j := (W.parts.symm 1).1
  ext i k
  have h := W.coord_bound b X (j,i,k)
  rw [hX,norm_zero,mul_zero,norm_le_zero_iff] at h
  simpa [complexCoord] using h

variable [Fintype I] [DecidableEq I] {c : Multiplier H E} {R : Projective c I}
    {O : Subring (Matrix I I E)} {N : ℕ}

theorem span_of_clearing [FaithfulSMul H E] (hO : OrderData R N O)
    {s : Set (Matrix I I E)} (h : ∃ q : ℕ, 0 < q ∧ ∀ X ∈ O, q • X ∈ Submodule.span E s) :
    Submodule.span E s = ⊤ := by
  obtain ⟨q,hq,h⟩ := h
  apply top_unique
  rw [← R.span,Submodule.span_le]
  intro X hx
  obtain ⟨a,ha,he⟩ := hO.full _ hx
  have hm := h _ he
  have hf : q • (a • X) = ((q : E) * a) • X := by
    ext i j
    simp only [Matrix.smul_apply]
    rw [nsmul_eq_mul,zsmul_eq_mul,smul_eq_mul,mul_assoc]
  rw [hf] at hm
  exact ((Submodule.span E s).smul_mem_iff
    (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (Int.cast_ne_zero.mpr ha) :
      (q : E) * a ≠ 0)).mp hm

theorem short_span [IsGalois ℚ E] [NeZero m] [FaithfulSMul H E]
    (hn : 0 < Fintype.card I) (hN : 0 < N) (hd : R.DivisionFixed)
    (hO : OrderData R N O) (hdet : ∀ X ∈ O, X.det ∈ whole E) :
    Submodule.span E {X ∈ O | ‖W.coord b X‖ ≤ sizeBound (Fintype.card I) m N} = ⊤ := by
  have hs : ∀ x ∈ W.lattice b O, x ≠ 0 → minLength (Fintype.card I) ≤ ‖x‖ := by
    rintro _ ⟨X,hX,rfl⟩ he
    have hx := hO.fixed _ hX
    exact W.large_det b R hn hx (hd _ hx (fun h => he (h ▸ map_zero _))) (hdet _ hX)
  obtain ⟨q,hq,he⟩ := short_generators (W.pairing b hO) Nat.card_pos hN (W.spans b hO)
    (minLength_pos _) hs
  let A := Submodule.span E {X ∈ O | ‖W.coord b X‖ ≤ sizeBound (Fintype.card I) m N}
  let L := (A.restrictScalars ℤ).map (W.coord b).toIntLinearMap
  have hL : Submodule.span ℤ {x ∈ W.lattice b O | ‖x‖ ≤ sizeBound (Fintype.card I) m N} ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨X,hX,rfl⟩,hh⟩
    exact ⟨X,show X ∈ A from Submodule.subset_span ⟨hX,hh⟩,rfl⟩
  apply span_of_clearing hO
  refine ⟨q,hq,fun X hX => ?_⟩
  obtain ⟨Y,hY,hy⟩ := hL (he (W.coord b X) ⟨X,hX,rfl⟩)
  have hh : Y = q • X := W.coord_injective b (hy.trans (map_nsmul _ _ _).symm)
  exact hh ▸ (show Y ∈ A from hY)

end Arch
end CrossedMatrices

/- # Uniform entry bounds at one embedding per central place -/

namespace CrossedMatrices
open NumberField Matrix
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {H : Subgroup Gal(E/ℚ)}
    {e : E →+* ℂ} {r n d : ℕ} {c : Multiplier H E}

noncomputable def entryBound (d n m : ℕ) := 2 * sizeBound n m (level d)

theorem basis_short (W : Arch H e r) (R : Projective c (Fin n))
    (h : Nat.card Gal(E/ℚ) ≤ d) (hn : 0 < n) (hd : R.DivisionFixed)
    (hc : R.Controlled d) :
    ∃ (m : ℕ) (O : Subring (Matrix (Fin n) (Fin n) E))
      (b : Module.Basis (Fin n × Fin n) E (Matrix (Fin n) (Fin n) E)),
      m ≤ d * (n*n) ∧ OrderData R (level d) O ∧ (∀ i, b i ∈ O) ∧
      ∀ i j a k, ‖e (W.t j (b i a k))‖ ≤ entryBound d n m := by
  obtain ⟨O,hO,ht⟩ := R.full_order h hc
  let m := r * (n*n)
  have hr : 0 < r := by
    by_contra! he
    have h0 := W.width
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at h0
    exact Nat.card_pos.ne h0
  let : NeZero m := ⟨(Nat.mul_pos hr (Nat.mul_pos hn hn)).ne'⟩
  let β : Fin m ≃ Fin r × Fin n × Fin n := Fintype.equivOfCardEq (by simp [m])
  have hspan := W.short_span β (by simpa using hn) (level_pos d) hd hO ht
  obtain ⟨b,hb⟩ := basis_in_span _ (Matrix.stdBasis E (Fin n) (Fin n)) hspan
  refine ⟨m,O,b,Nat.mul_le_mul_right _ (W.width_le.trans h),hO,fun i => (hb i).1,
    fun i j a k => ?_⟩
  apply (W.coord_bound β (b i) (j,a,k)).trans
  exact mul_le_mul_of_nonneg_left (by simpa using (hb i).2) (by norm_num)

end CrossedMatrices

/- # Recovering central elements from integral traces against cyclotomic powers -/

namespace CrossedMatrices
open NumberField Finset
open scoped Classical
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime] {z : E}

theorem character_sum (hz : IsPrimitiveRoot z p) (g : Gal(E/ℚ)) :
    (∑ i ∈ Finset.range p, z⁻¹ ^ i * g (z^i)) = if g z = z then (p : E) else 0 := by
  have hn := hz.ne_zero hp.out.ne_zero
  simp only [map_pow,← mul_pow]
  split
  · rename_i h
    simp [h,inv_mul_cancel₀ hn]
  · rename_i h
    have he : (z⁻¹*g z)^p = 1 := by rw [mul_pow,inv_pow,← map_pow,hz.pow_eq_one,inv_one,map_one,one_mul]
    have h0 := geom_sum_mul (z⁻¹*g z) p
    rw [he,sub_self] at h0
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (mt (inv_mul_eq_one₀ hn).mp (Ne.symm h)))

theorem recover (hz : IsPrimitiveRoot z p) (x : E) (h : ∀ g : Gal(E/ℚ), g z = z → g x = x) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Nat.card Gal(E/ℚ) ∧
      (∑ i ∈ Finset.range p, z⁻¹ ^ i * fieldSum (z^i*x)) = (m : E) * p * x := by
  let J := (univ : Finset Gal(E/ℚ)).filter (fun g => g z = z)
  have hm : 0 < J.card := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨J.card,hm,by rw [Nat.card_eq_fintype_card]; exact card_le_univ _,?_⟩
  simp only [fieldSum_formula,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ g : Gal(E/ℚ), if g z = z then (p : E) * x else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      change ∑ i ∈ Finset.range p, z⁻¹^i * g (z^i*x) = _
      simp only [map_mul,← mul_assoc,← Finset.sum_mul,character_sum hz g]
      split
      · rename_i he; rw [h g he]
      · rw [zero_mul]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]

end CrossedMatrices

/- # A finite set for bounded integral central elements, independent of the field -/

namespace CrossedMatrices
open NumberField
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Field F] [CharZero F] {p d : ℕ} [hp : Fact p.Prime] {z : E} {C : ℝ}

theorem integral_sum {x : E} (h : x ∈ whole E) : ∃ a : ℤ, fieldSum x = (a : E) := by
  have hv := sum_whole h
  rw [fieldSum_eq] at hv ⊢
  obtain ⟨y,hy⟩ := hv
  have hi : IsIntegral ℤ (Algebra.trace ℚ E x) := IsIntegral.tower_bot
    (algebraMap ℚ E).injective (by rw [← hy]; exact y.property)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨a,by rw [← ha]; simp⟩

def bounds (d : ℕ) (C : ℝ) := Set.Icc (-⌈(d : ℝ)*C⌉) ⌈(d : ℝ)*C⌉

theorem bounded_trace (e : E →+* ℂ) (hd : Nat.card Gal(E/ℚ) ≤ d) (hz : IsPrimitiveRoot z p)
    {x : E} (hx : x ∈ whole E) (hC : ∀ g : Gal(E/ℚ), ‖e (g x)‖ ≤ C) (i : ℕ) :
    ∃ a : bounds d C, fieldSum (z^i*x) = (a.val : E) := by
  have hi : z ∈ whole E := ⟨⟨z,hz.isIntegral hp.out.pos⟩,rfl⟩
  obtain ⟨a,ha⟩ := integral_sum ((whole E).mul_mem ((whole E).pow_mem hi i) hx)
  have h (g : Gal(E/ℚ)) : ‖e (g (z^i*x))‖ ≤ C := by
    have he : e (g z)^p = 1 := by rw [← map_pow,← map_pow,hz.pow_eq_one,map_one,map_one]
    rw [map_mul,map_mul,map_pow,map_pow,norm_mul,norm_pow,
      Complex.norm_eq_one_of_pow_eq_one he hp.out.ne_zero,one_pow,one_mul]
    exact hC g
  have hh : |(a : ℝ)| ≤ d*C := by
    rw [← Complex.norm_intCast,← map_intCast e a,← ha,fieldSum_formula,map_sum]
    apply (norm_sum_le _ _).trans
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun g _ => h g)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
      ((norm_nonneg _).trans (hC 1)))
  have hm : |a| ≤ ⌈(d : ℝ)*C⌉ := by exact_mod_cast (hh.trans (Int.le_ceil _))
  exact ⟨⟨a,abs_le.mp hm⟩,ha⟩

def palette (d p : ℕ) (z : F) (C : ℝ) : Set F :=
  Set.range (fun a : Fin (d+1) × (Fin p → bounds d C) =>
    (∑ i : Fin p, z⁻¹ ^ i.val * ((a.2 i).val : F)) / ((a.1.val : F)*p))

omit [CharZero F] in
theorem palette_finite (d p : ℕ) (z : F) (C : ℝ) : (palette d p z C).Finite := by
  let : Finite (bounds d C) := (Set.finite_Icc _ _).to_subtype
  exact Set.finite_range _

theorem palette_mem (e : E →+* ℂ) (ι : E →+* F) (hd : Nat.card Gal(E/ℚ) ≤ d)
    (hz : IsPrimitiveRoot z p) {x : E} (hx : x ∈ whole E)
    (h : ∀ g : Gal(E/ℚ), g z = z → g x = x)
    (hC : ∀ g : Gal(E/ℚ), ‖e (g x)‖ ≤ C) : ι x ∈ palette d p (ι z) C := by
  obtain ⟨m,hm,hn,he⟩ := recover hz x h
  choose a ha using bounded_trace e hd hz hx hC
  refine ⟨(⟨m,Nat.lt_succ_of_le (hn.trans hd)⟩,fun i => a i.val),?_⟩
  apply (div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    : (m : F) * p ≠ 0)).mpr
  have ht := congrArg ι he
  rw [← Fin.sum_univ_eq_sum_range] at ht
  simp only [ha,map_sum,map_mul,map_intCast,map_natCast,map_pow,map_inv₀] at ht
  exact ht.trans (mul_comm _ _)

end CrossedMatrices

/- # Bounds for pair and triple traces at every embedding -/

namespace CrossedMatrices.Arch
open NumberField Matrix
variable {E : Type} [Field E] [NumberField E] {H : Subgroup Gal(E/ℚ)}
    {e : E →+* ℂ} {r n : ℕ} (W : Arch H e r)

def Small (A : Matrix (Fin n) (Fin n) E) (C : ℝ) : Prop :=
  ∀ i a k, ‖e (W.t i (A a k))‖ ≤ C

variable {W} {A B : Matrix (Fin n) (Fin n) E} {C D : ℝ}

theorem Small.mul (ha : W.Small A C) (hb : W.Small B D) :
    W.Small (A*B) (n * (C*D)) := by
  intro i a k
  rw [Matrix.mul_apply,map_sum,map_sum]
  apply (norm_sum_le _ _).trans
  have hh (j : Fin n) : ‖e (W.t i (A a j * B j k))‖ ≤ C*D := by
    rw [map_mul,map_mul,norm_mul]
    exact mul_le_mul (ha i a j) (hb i j k) (norm_nonneg _) ((norm_nonneg _).trans (ha i a j))
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j

theorem Small.trace (ha : W.Small A C) (hx : ∀ g : H, g • A.trace = A.trace)
    (g : Gal(E/ℚ)) : ‖e (g A.trace)‖ ≤ n*C := by
  obtain ⟨⟨i,h⟩,rfl⟩ := W.split.surjective g
  change ‖e (W.t i (h.val A.trace))‖ ≤ _
  rw [show h.val A.trace = A.trace from hx h,Matrix.trace,map_sum,map_sum]
  apply (norm_sum_le _ _).trans
  simpa [Matrix.diag_apply] using Finset.sum_le_sum (s := Finset.univ) fun j _ => ha i j j

end CrossedMatrices.Arch

/- # Extending a matrix basis by applying a field embedding -/

namespace CrossedMatrices
open Matrix
variable {I E F : Type} [Fintype I] [DecidableEq I] [Field E] [Field F]

abbrev MatBasis (I E : Type) [Fintype I] [Field E] :=
  Module.Basis (I × I) E (Matrix I I E)

theorem map_scale (ι : E →+* F) (a : E) (X : Matrix I I E) :
    ι.mapMatrix (a • X) = ι a • ι.mapMatrix X := by
  ext i j
  exact map_mul ι a (X i j)

theorem basis_extension (ι : E →+* F) (b : MatBasis I E) :
    ∃ B : MatBasis I F, ∀ i, B i = ι.mapMatrix (b i) := by
  let u (i : I × I) := ι.mapMatrix (b i)
  let S := Submodule.span F (Set.range u)
  have he (X : Matrix I I E) : ι.mapMatrix X ∈ S := by
    rw [← b.sum_repr X,map_sum]
    apply S.sum_mem
    intro j _
    rw [map_scale]
    exact S.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  have ht : ⊤ ≤ S := by
    rw [← (Matrix.stdBasis F I I).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    rw [Matrix.stdBasis_eq_single]
    have h := he (Matrix.single i j 1)
    rw [RingHom.mapMatrix_apply,Matrix.map_single,map_one] at h
    exact h
  refine ⟨basisOfTopLeSpanOfCardEqFinrank u ht (by simp [Module.finrank_matrix]),fun i => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

abbrev Code (I F : Type) := ((I × I) → (I × I) → F) × ((I × I) → (I × I) → (I × I) → F)

noncomputable def table (b : MatBasis I F) : Code I F :=
  (fun i j => (b i * b j).trace, fun i j k => (b i * b j * b k).trace)

def codeSet (I : Type) (P Q : Set F) : Set (Code I F) :=
  {a | ∀ i j, a i j ∈ P} ×ˢ {a | ∀ i j k, a i j k ∈ Q}

omit [Field F] [DecidableEq I] in
theorem codeSet_finite {P Q : Set F} (hp : P.Finite) (hq : Q.Finite) :
    (codeSet I P Q).Finite := by
  exact (Set.Finite.pi' (fun _ => Set.Finite.pi' fun _ => hp)).prod
    (Set.Finite.pi' (fun _ => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hq))

theorem lift_product (ι : E →+* F) (b : MatBasis I E) (B : MatBasis I F)
    (hB : ∀ i, B i = ι.mapMatrix (b i)) (i j : I × I) :
    (table B).1 i j = ι (b i * b j).trace := by
  change (B i * B j).trace = _
  rw [hB,hB,← map_mul,RingHom.mapMatrix_apply,AddMonoidHom.map_trace]

theorem lift_triple (ι : E →+* F) (b : MatBasis I E) (B : MatBasis I F)
    (hB : ∀ i, B i = ι.mapMatrix (b i)) (i j k : I × I) :
    (table B).2 i j k = ι (b i * b j * b k).trace := by
  change (B i * B j * B k).trace = _
  rw [hB,hB,hB,← map_mul,← map_mul,RingHom.mapMatrix_apply,AddMonoidHom.map_trace]

end CrossedMatrices

/- # Finitely many trace tables suffice for all the bounded models -/

namespace CrossedMatrices
open NumberField Matrix PrimeLift
variable {F : Type} [Field F]

noncomputable def possibilities (d n p : ℕ) (z : F) : Set (Code (Fin n) F) :=
  ⋃ m ∈ Set.Iic (d * (n*n)),
    let C := entryBound d n m
    let D := (n : ℝ)*(C*C)
    codeSet (Fin n) (palette d p z (n*D)) (palette d p z (n*(n*(D*C))))

theorem possibilities_finite (d n p : ℕ) (z : F) : (possibilities d n p z).Finite :=
  (Set.finite_Iic _).biUnion fun _ _ =>
    codeSet_finite (palette_finite _ _ _ _) (palette_finite _ _ _ _)

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [CharZero F]
    {e : E →+* ℂ} {r n d p : ℕ} [Fact p.Prime] {z : E}
    {c : Multiplier (Layer.cycloFix z) E}

theorem table_mem (W : Arch (Layer.cycloFix z) e r) (ι : E →+* F)
    (R : Projective c (Fin n)) (hz : IsPrimitiveRoot z p)
    (h : Nat.card Gal(E/ℚ) ≤ d) (hn : 0 < n) (hd : R.DivisionFixed)
    (hc : R.Controlled d) :
    ∃ B : MatBasis (Fin n) F,
      table B ∈ possibilities d n p (ι z) ∧
      ∀ i, ∃ X, R.Fixed X ∧ B i = ι.mapMatrix X := by
  obtain ⟨m,O,b,hm,hO,hb,hb'⟩ := basis_short W R h hn hd hc
  obtain ⟨B,hB⟩ := basis_extension ι b
  have he (i) : W.Small (b i) (entryBound d n m) := hb' i
  have ht {X} (hx : X ∈ O) {C : ℝ} (hs : W.Small X C) :
      ι X.trace ∈ palette d p (ι z) (n*C) := by
    have hf := R.fixed_trace (hO.fixed _ hx)
    exact palette_mem e ι h hz (hO.integral _ hx) (fun g hg => hf ⟨g,hg⟩) (hs.trace hf)
  refine ⟨B,Set.mem_iUnion₂.mpr ⟨m,hm,?_⟩,fun i => ⟨_,hO.fixed _ (hb i),hB i⟩⟩
  constructor
  · intro i j
    rw [lift_product ι b B hB]
    exact ht (O.mul_mem (hb i) (hb j)) ((he i).mul (he j))
  · intro i j k
    rw [lift_triple ι b B hB]
    exact ht (O.mul_mem (O.mul_mem (hb i) (hb j)) (hb k)) (((he i).mul (he j)).mul (he k))

end CrossedMatrices

/- # The pair and triple traces determine the product -/

namespace CrossedMatrices
open Matrix
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]

omit [DecidableEq I] in
theorem test_basis_right (b : MatBasis I F) {X Y : Matrix I I F}
    (h : ∀ i, (X * b i).trace = (Y * b i).trace) : X = Y := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  rw [← b.sum_repr A]
  simp only [Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,h]

theorem table_equiv (b u : MatBasis I F) (h : table b = table u) :
    ∃ f : Matrix I I F ≃ₐ[F] Matrix I I F, ∀ i, f (b i) = u i := by
  let f := b.equiv u (Equiv.refl _)
  have hf (i) : f (b i) = u i := b.equiv_apply _ _ _
  have hp (i j) : (b i * b j).trace = (u i * u j).trace :=
    congrArg (fun t => t.1 i j) h
  have ht (i j k) : (b i * b j * b k).trace = (u i * u j * u k).trace :=
    congrArg (fun t => t.2 i j k) h
  have hh (X : Matrix I I F) (j) : (f X * u j).trace = (X * b j).trace := by
    rw [← b.sum_repr X]
    simp only [map_sum,map_smul,hf,Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,
      Matrix.trace_smul,hp]
  have hb (i j) : f (b i * b j) = u i * u j :=
    test_basis_right u fun k => (hh _ _).trans (ht i j k)
  have hm (X Y : Matrix I I F) : f (X*Y) = f X * f Y := by
    have hy (i) : f (b i * Y) = u i * f Y := by
      rw [← b.sum_repr Y]
      simp only [Finset.mul_sum,Matrix.mul_smul,map_sum,map_smul,hf,hb]
    rw [← b.sum_repr X]
    simp only [Finset.sum_mul,Matrix.smul_mul,map_sum,map_smul,hf,hy]
  have h1 : f 1 = 1 := by
    obtain ⟨A,hA⟩ := f.surjective 1
    simpa [hA] using (hm A 1).symm
  exact ⟨AlgEquiv.ofLinearEquiv f h1 hm,hf⟩

theorem inner_matrix (f : Matrix I I F ≃ₐ[F] Matrix I I F) :
    ∃ B : Frame I F, ∀ X, f X * B.val = B.val * X := by
  let e : Matrix I I F ≃ₐ[F] Module.End F (I → F) := Matrix.toLinAlgEquiv'
  obtain ⟨T,hT⟩ := (e.symm.trans (f.trans e)).eq_linearEquivConjAlgEquiv
  let U := LinearMap.GeneralLinearGroup.ofLinearEquiv T
  let B : Frame I F := Units.map e.symm.toAlgHom.toMonoidHom U
  have hb : e B.val = T.toLinearMap := e.apply_symm_apply U.val
  refine ⟨B,fun X => ?_⟩
  apply e.injective
  have h : e (f X) = T.conjAlgEquiv F (e X) := by
    rw [← hT,AlgEquiv.trans_apply,AlgEquiv.trans_apply,e.symm_apply_apply]
  rw [map_mul,map_mul,hb,h]
  ext v
  simp [LinearEquiv.conjAlgEquiv_apply]

theorem table_conjugacy (b u : MatBasis I F) (h : table b = table u) :
    ∃ B : Frame I F, ∀ i, chart B (u i) = b i := by
  obtain ⟨f,hf⟩ := table_equiv b u h
  obtain ⟨B,hB⟩ := inner_matrix f
  refine ⟨B,fun i => ?_⟩
  apply B.isUnit.mul_right_inj.mp
  rw [chart_spec,← hf,hB]

end CrossedMatrices

/- # Actions fixing the same basis differ by a scalar cochain -/

namespace CrossedMatrices
open Matrix

variable {I F G : Type} [Fintype I] [DecidableEq I] [Field F]
    [Group G] [MulSemiringAction G F] {c d : Multiplier G F}

theorem scalar_of_basis (b : MatBasis I F) (M : Matrix I I F)
    (h : ∀ i, b i * M = M * b i) : ∃ a : F, M = a • (1 : Matrix I I F) := by
  have he (X : Matrix I I F) : X * M = M * X := by
    rw [← b.sum_repr X]
    simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,h]
  obtain ⟨a,ha⟩ := Matrix.mem_range_scalar_of_commute_single (M := M) (fun _ _ _ => he _)
  exact ⟨a,by rw [← ha,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]⟩

namespace Projective
variable (R : Projective c I) (S : Projective d I)

theorem proportional (b : MatBasis I F) (hr : ∀ i, R.Fixed (b i))
    (hs : ∀ i, S.Fixed (b i)) (g : G) : ∃ a : F, R.T g = a • S.T g := by
  have he (i : I × I) : b i * (R.T g * (S.T g)⁻¹) = R.T g * (S.T g)⁻¹ * b i := by
    apply (S.unit g).mul_left_inj.mp
    rw [mul_assoc, mul_assoc (R.T g),S.inv_mul,mul_one,mul_assoc,← hs i g,
      ← mul_assoc, mul_assoc (R.T g),S.inv_mul,mul_one,hr i g]
  obtain ⟨a,ha⟩ := scalar_of_basis b _ he
  have hh := congrArg (fun X => X * S.T g) ha
  rw [mul_assoc,S.inv_mul,mul_one,Matrix.smul_mul,one_mul] at hh
  exact ⟨a,hh⟩

theorem ratio_law [Nonempty I] (u : G → F) (hu : ∀ g, R.T g = u g • S.T g)
    (g h : G) : c.val g h * u (g*h) = u g * (g • u h) * d.val g h := by
  apply smul_left_injective F (S.unit (g*h)).ne_zero
  change (c.val g h * u (g*h)) • S.T (g*h) = _ • S.T (g*h)
  rw [← smul_smul,← hu,← R.mul,hu g,hu h,act_scalar,Matrix.smul_mul (u g),
    Matrix.mul_smul _ (g • u h),S.mul,smul_smul,smul_smul]

variable [TopologicalSpace G]

theorem comparison [Nonempty I] (b : MatBasis I F) (hr : ∀ i, R.Fixed (b i))
    (hs : ∀ i, S.Fixed (b i)) (lr : IsLocallyConstant R.T) (ls : IsLocallyConstant S.T) :
    ∃ u : G → F, IsLocallyConstant u ∧ (∀ g, u g ≠ 0) ∧
      ∀ g h, c.val g h * u (g*h) = u g * (g • u h) * d.val g h := by
  choose u hu using R.proportional S b hr hs
  refine ⟨u,?_,?_,R.ratio_law S u hu⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [lr.eventually_eq g,ls.eventually_eq g] with h ha hb
    apply smul_left_injective F (S.unit g).ne_zero
    change u h • S.T g = u g • S.T g
    rw [← hu g,← hb,← hu,ha]
  · intro g he
    apply (R.unit g).ne_zero
    rw [hu,he,zero_smul]

theorem compare_tables [Nonempty I] (b v : MatBasis I F)
    (hb : ∀ i, R.Fixed (b i)) (hv : ∀ i, S.Fixed (v i))
    (lr : IsLocallyConstant R.T) (ls : IsLocallyConstant S.T)
    (lc : ∀ x : F, IsLocallyConstant fun g : G => g • x)
    (h : table b = table v) :
    ∃ u : G → F, IsLocallyConstant u ∧ (∀ g, u g ≠ 0) ∧
      ∀ g h, c.val g h * u (g*h) = u g * (g • u h) * d.val g h := by
  obtain ⟨B,hB⟩ := table_conjugacy b v h
  refine R.comparison (S.changeFrame B) b hb ?_ lr ?_
  · intro i
    rw [← hB i,(S.changeFrame B).fixed_iff]
    intro g
    rw [← S.chart_act B,(S.fixed_iff _).mp (hv i)]
  · have hM : IsLocallyConstant (fun g : G => g • B.val) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro g
      have h1 (a : I × I) := (lc (B.val a.1 a.2)).eventually_eq g
      filter_upwards [Filter.eventually_all.mpr h1] with h hh
      exact Matrix.ext (fun i j => hh (i,j))
    exact ls.comp₂ hM (fun X Y => (B⁻¹).val * X * Y)

end Projective
end CrossedMatrices

/- # A finite coset space on which a locally constant cocycle descends -/

namespace PrimeLift
open IntermediateField CrossedMatrices

variable {H : Subgroup Absolute}

theorem character_kernel (hH : IsOpen (H : Set Absolute))
    (u : H → Omega) (hu : IsLocallyConstant u) (hn : ∀ g, u g ≠ 0)
    (hm : ∀ g h, u (g*h) = u g * g.val (u h)) :
    ∃ (N : Subgroup H) (K : FieldPart), Finite (H ⧸ N) ∧
      (∀ h : H, h ∈ N ↔ u h = 1) ∧
      ∀ h : H, h ∈ N ↔ ∀ x : K, h.val x = x := by
  have h1 : u 1 = 1 := by
    have h := hm 1 1
    rw [one_mul] at h
    exact mul_left_cancel₀ (hn 1) ((h.symm.trans (mul_one _).symm) : u 1 * u 1 = u 1 * 1)
  let N : Subgroup H := {
    carrier := {g | u g = 1}
    one_mem' := h1
    mul_mem' := fun {a b} ha hb => by
      change u (a*b) = 1
      rw [hm,show u b = 1 from hb,map_one,mul_one]; exact ha
    inv_mem' := fun {a} ha => by
      have h := hm a⁻¹ a
      rw [inv_mul_cancel,h1,show u a = 1 from ha,map_one,mul_one] at h
      exact h.symm }
  have ho : IsOpen (N : Set H) := hu.isOpen_fiber 1
  let M := N.map H.subtype
  have hM : IsOpen (M : Set Absolute) := hH.isOpenMap_subtype_val _ ho
  let C : ClosedSubgroup Absolute := ⟨M,M.isClosed_of_isOpen hM⟩
  let K := fixedField M
  refine ⟨N,K,?_,fun _ => Iff.rfl,?_⟩
  · let : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
    let : Finite (Set.range u) := hu.range_finite.to_subtype
    let t : (H ⧸ N) → H := Quotient.out
    let f (i : H ⧸ N) : Set.range u := ⟨u (t i),Set.mem_range_self _⟩
    apply Finite.of_injective f
    intro i j h
    have he : u (t i) = u (t j) := congrArg Subtype.val h
    have hf : (t i)⁻¹ * t j ∈ N := by
      change u _ = 1
      rw [hm,← he,← hm,inv_mul_cancel,h1]
    exact (QuotientGroup.out_eq' i).symm.trans ((QuotientGroup.eq.mpr hf).trans
      (QuotientGroup.out_eq' j))
  · intro h
    have he : K.fixingSubgroup = M := InfiniteGalois.fixingSubgroup_fixedField C
    have hh : h ∈ N ↔ h.val ∈ M :=
      ⟨fun h' => ⟨h,h',rfl⟩,fun ⟨a,ha,hah⟩ => (H.subtype_injective hah : a = h) ▸ ha⟩
    rw [hh,← he,IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x => h _ x.property,fun h x hx => h ⟨x,hx⟩⟩

end PrimeLift

/- # A scalar Hilbert 90 argument for locally constant cocycles -/

namespace PrimeLift
open IntermediateField CrossedMatrices
variable {H : Subgroup Absolute}

theorem continuous_ninety (hH : IsOpen (H : Set Absolute))
    (u : H → Omega) (hu : IsLocallyConstant u) (hn : ∀ g, u g ≠ 0)
    (hm : ∀ g h, u (g*h) = u g * g.val (u h)) :
    ∃ x : Omega, x ≠ 0 ∧ ∀ g : H, u g * g.val x = x := by
  classical
  obtain ⟨N,K,hf,hN,hK⟩ := character_kernel hH u hu hn hm
  let : Fintype (H ⧸ N) := Fintype.ofFinite _
  let t : H ⧸ N → H := Quotient.out
  have ht (i : H ⧸ N) : (↑(t i) : H ⧸ N) = i := QuotientGroup.out_eq' _
  let f (i : H ⧸ N) : K →* Omega :=
    (t i).val.toAlgHom.toMonoidHom.comp (algebraMap K Omega).toMonoidHom
  have hi : Function.Injective f := by
    intro i j he
    have h : (t i)⁻¹ * t j ∈ N := by
      rw [hK]
      intro x
      change (t i).val.symm ((t j).val x) = _
      rw [← show (t i).val x = (t j).val x from DFunLike.congr_fun he x]
      exact AlgEquiv.symm_apply_apply _ _
    exact (ht i).symm.trans ((QuotientGroup.eq.mpr h).trans (ht j))
  have he : ∃ a : K, ∑ i, f i a • u (t i) ≠ 0 := by
    by_contra! h
    exact hn (t (↑(1:H) : H ⧸ N))
      (separate_one (⊥ : Submodule Omega Omega) f hi (fun i => u (t i)) h (↑(1:H) : H ⧸ N))
  obtain ⟨a,ha⟩ := he
  refine ⟨_,ha,fun g => ?_⟩
  simp only [smul_eq_mul,map_sum,Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun i => ?_)
  let h := (t (g • i))⁻¹ * (g*t i)
  have hh : h ∈ N := by
    apply QuotientGroup.eq.mp
    change (↑(t (g • i)) : H ⧸ N) = g • (↑(t i) : H ⧸ N)
    rw [ht,ht]
  have h1 : u (t (g • i)) = u (g*t i) := by
    rw [show g*t i = t (g • i) * h by unfold h; group,hm,(hN _).mp hh,map_one,mul_one]
  have h2 : (t (g • i)).val a = (g*t i).val a := by
    rw [show g*t i = t (g • i) * h by unfold h; group]
    change _ = (t (g • i)).val (h.val a)
    rw [(hK h).mp hh a]
  change u g * g.val ((t i).val a * u (t i)) = (t (g • i)).val a * u (t (g • i))
  rw [h1,h2,hm,map_mul]
  change _ = g.val ((t i).val a) * _
  ring

end PrimeLift

/- # From scalar coboundaries to continuous prime-order coboundaries -/

namespace PrimeLift
open CrossedMatrices
variable {H : Subgroup Absolute} {p : ℕ} [hp : Fact p.Prime] {z : Omega}

theorem powers_injective (hz : IsPrimitiveRoot z p) :
    Function.Injective (fun a : ZMod p => z^a.val) :=
  fun a b h => ZMod.val_injective p (hz.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

theorem root_exponents (hz : IsPrimitiveRoot z p) (w : H → Omega)
    (hw : IsLocallyConstant w) (hn : ∀ g, w g ^ p = 1) :
    ∃ a : H → ZMod p, IsLocallyConstant a ∧ ∀ g, z ^ (a g).val = w g := by
  have he (g : H) : ∃ r : ZMod p, z ^ r.val = w g := by
    obtain ⟨i,hi,ha⟩ := hz.eq_pow_of_pow_eq_one (hn g)
    exact ⟨(i : ZMod p),by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi,ha]⟩
  choose a ha using he
  refine ⟨a,?_,ha⟩
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    (hw.eventually_eq g).mono fun h hh => powers_injective hz ((ha h).trans (hh.trans (ha g).symm))

theorem reduce_scalar (hH : IsOpen (H : Set Absolute)) (hz : IsPrimitiveRoot z p)
    (hs : ∀ g : H, g.val z = z)
    (c d : H → H → ZMod p) (u : H → Omega) (hu : IsLocallyConstant u)
    (hn : ∀ g, u g ≠ 0)
    (he : ∀ g h, z^(c g h).val * u (g*h) = u g * g.val (u h) * z^(d g h).val) :
    ∃ a : H → ZMod p, IsLocallyConstant a ∧ ∀ g h, c g h - d g h = cob a g h := by
  have h1 (i : ℕ) : (z^i)^p = 1 := by rw [pow_right_comm,hz.pow_eq_one,one_pow]
  have hm (g h : H) : u (g*h)^p = u g^p * g.val (u h ^ p) := by
    have h' := congrArg (fun x => x^p) (he g h)
    simpa only [mul_pow,h1,one_mul,mul_one,map_pow] using h'
  obtain ⟨x,hx,hv⟩ := continuous_ninety hH (fun g => u g^p) (hu.comp (· ^ p))
    (fun g => pow_ne_zero p (hn g)) hm
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.out.pos
  have hny : y ≠ 0 := fun h => hx (hy.symm.trans (by rw [h,zero_pow hp.out.ne_zero]))
  let w (g : H) := u g * g.val y / y
  have hw (g : H) : w g ^ p = 1 := by
    unfold w
    rw [div_pow,mul_pow,← map_pow,hy,hv,div_self hx]
  have lc : IsLocallyConstant (fun g : H => g.val y) :=
    (lc_omega y).comp_continuous continuous_subtype_val
  obtain ⟨a,ha,hw'⟩ := root_exponents hz w (hu.comp₂ lc (fun r t => r*t/y)) hw
  refine ⟨a,ha,fun g h => ?_⟩
  have hn' : z^(c g h).val * w (g*h) = w g * g.val (w h) * z^(d g h).val := by
    unfold w
    rw [map_div₀,map_mul,← mul_div_assoc,← mul_assoc,he]
    change _ = u g * g.val y / y *
      (g.val (u h) * (g*h).val y / g.val y) * _
    have hg : g.val y ≠ 0 := by simp [hny]
    field_simp
  unfold cob
  rw [sub_eq_sub_iff_add_eq_add]
  apply powers_injective hz
  change z^(_ + _ : ZMod p).val = z^(_ + _ : ZMod p).val
  rw [Layer.pow_add hz,Layer.pow_add hz,Layer.pow_add hz,hw',hw',hw',hn']
  rw [← hw' h,map_pow,hs]

end PrimeLift

/- # Transfer of continuous degree-two coboundaries with trivial coefficients

Compare the abstract (non-topological) restriction argument at
https://github.com/lefttosolve2/open-math-agents/blob/cff157b36e5256559361542db187a12b083d6671/proofs/Erdos1160.erdos_1160.R1.H1.R1.H2.lean#L1407-L1431
via LTS Wiki declaration 110025. Here we use a transversal formula on inhomogeneous
cochains to retain local constancy.
-/

namespace PrimeLift
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} {H : Subgroup G}

theorem coset_lc (hH : IsOpen (H : Set G)) (i : G ⧸ H) :
    IsLocallyConstant (fun g : G => g • i) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro j
  have he : (fun g : G => g • i) ⁻¹' {j} =
      (fun g : G => (g * i.out)⁻¹ * j.out) ⁻¹' (H : Set G) := by
    ext g
    change g • i = j ↔ (g * i.out)⁻¹ * j.out ∈ H
    rw [← QuotientGroup.eq]
    change _ ↔ g • (↑i.out : G ⧸ H) = (↑j.out : G ⧸ H)
    rw [QuotientGroup.out_eq',QuotientGroup.out_eq']
  rw [he]
  exact hH.preimage (by fun_prop)

theorem transfer_scalar [hp : Fact p.Prime] [Fintype (G ⧸ H)]
    (hH : IsOpen (H : Set G)) (hn : (Fintype.card (G ⧸ H) : ZMod p) ≠ 0)
    (c : G → G → ZMod p) (hc : Cocycle c)
    (hl : IsLocallyConstant fun x : G × G => c x.1 x.2)
    (b : H → ZMod p) (hb : IsLocallyConstant b)
    (he : ∀ x y : H, c x y = cob b x y) :
    ∃ u : G → ZMod p, IsLocallyConstant u ∧ ∀ x y, c x y = cob u x y := by
  classical
  let t : (G ⧸ H) → G := Quotient.out
  have ht (i : G ⧸ H) : (↑(t i) : G ⧸ H) = i := QuotientGroup.out_eq' _
  have hmem (x : G) (i : G ⧸ H) : (t (x • i))⁻¹ * (x * t i) ∈ H := by
    apply QuotientGroup.eq.mp
    change (↑(t (x • i)) : G ⧸ H) = x • (↑(t i) : G ⧸ H)
    rw [ht,ht]
  let r (x : G) (i : G ⧸ H) : H := ⟨_,hmem x i⟩
  have hr (x : G) (i : G ⧸ H) : t (x • i) * (r x i).val = x*t i := mul_inv_cancel_left _ _
  have hm (x y : G) (i : G ⧸ H) : r (x*y) i = r x (y • i) * r y i := by
    apply Subtype.ext
    change (t ((x*y) • i))⁻¹ * (x*y*t i) =
      (t (x • y • i))⁻¹ * (x*t (y • i)) * ((t (y • i))⁻¹ * (y*t i))
    rw [mul_smul]; group
  let q (x : G) (i : G ⧸ H) := c x (t i) - c (t (x • i)) (r x i) + b (r x i)
  have hq (x y : G) (i : G ⧸ H) : q x (y • i) + q y i - q (x*y) i = c x y := by
    have e1 := hc.2.2 x y (t i)
    have e2 := hc.2.2 x (t (y • i)) (r y i)
    have e3 := hc.2.2 (t (x • y • i)) (r x (y • i)) (r y i)
    rw [hr] at e2
    rw [hr,he,cob] at e3
    unfold q
    rw [hm,mul_smul,Subgroup.coe_mul]
    linear_combination (norm := abel) -e1 + e2 - e3
  have hq' (i : G ⧸ H) : IsLocallyConstant fun x => q x i := by
    have h1 : Continuous (fun x : G => t (x • i)) := ((coset_lc hH i).comp t).continuous
    have h2 : Continuous (fun x : G => r x i) := by
      apply Continuous.subtype_mk
      exact h1.inv.mul (continuous_id.mul continuous_const)
    have h3 : IsLocallyConstant (fun x : G => c x (t i)) :=
      hl.comp_continuous (continuous_id.prodMk continuous_const)
    have h4 : IsLocallyConstant (fun x : G => c (t (x • i)) (r x i)) :=
      hl.comp_continuous (h1.prodMk (continuous_subtype_val.comp h2))
    exact (h3.comp₂ h4 (· - ·)).comp₂ (hb.comp_continuous h2) (· + ·)
  let n := (Fintype.card (G ⧸ H) : ZMod p)
  refine ⟨fun x => n⁻¹ * ∑ i, q x i,(locally_constant_pi hq').comp (fun f => n⁻¹ * ∑ i, f i),?_⟩
  intro x y
  have hy := Equiv.sum_comp (MulAction.toPerm y) (q x)
  change ∑ i, q x (y • i) = _ at hy
  change _ = n⁻¹ * _ + n⁻¹ * _ - n⁻¹ * _
  rw [← mul_add,← mul_sub,← hy,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp only [hq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (inv_mul_cancel_left₀ hn _).symm

end PrimeLift

/- # Restriction to the cyclotomic stabilizer detects the obstruction class -/

namespace PrimeLift
open CrossedMatrices
variable {p : ℕ} [hp : Fact p.Prime] {z : Omega}

noncomputable def rootGroup (z : Omega) := MulAction.stabilizer Absolute z

theorem root_open (z : Omega) : IsOpen (rootGroup z : Set Absolute) :=
  (lc_omega z).isOpen_fiber z

theorem root_index (hz : IsPrimitiveRoot z p) :
    ∃ f : Fintype (Absolute ⧸ rootGroup z),
      @Fintype.card (Absolute ⧸ rootGroup z) f < p := by
  classical
  let O := MulAction.orbit Absolute z
  let : Fintype O := (lc_omega z).range_finite.fintype
  let e : O ≃ (Absolute ⧸ rootGroup z) := MulAction.orbitEquivQuotientStabilizer _ _
  let f := Fintype.ofEquiv O e
  refine ⟨f,?_⟩
  have he (x : O) : ∃ i : Fin p, z^i.val = x.val := by
    obtain ⟨a,ha⟩ := x.property
    have hx : x.val ^ p = 1 := by rw [← ha,← smul_pow',hz.pow_eq_one,smul_one]
    obtain ⟨i,hi,hi'⟩ := hz.eq_pow_of_pow_eq_one hx
    exact ⟨⟨i,hi⟩,hi'⟩
  choose i hi using he
  have hinj : Function.Injective i := fun a b h => Subtype.ext (by rw [← hi a,← hi b,h])
  have h0 : (0 : Fin p) ∉ Set.range i := by
    rintro ⟨a,ha⟩
    have hx := hi a
    rw [ha,Fin.val_zero,pow_zero] at hx
    obtain ⟨g,hg⟩ := a.property
    exact hz.ne_one hp.out.one_lt (g.injective (hg.trans (hx.symm.trans (map_one g).symm)))
  rw [← Fintype.card_congr e]
  simpa using Fintype.card_lt_of_injective_of_notMem i hinj h0

namespace Layer
variable {P Q : Type} [Group P] [Group Q] (L : Layer p P Q)

omit hp in
theorem lc_factor {u : Absolute →* Q} (hu : IsLocallyConstant u) :
    IsLocallyConstant fun x : Absolute × Absolute => L.factor u x.1 x.2 := by
  have h1 := hu.comp_continuous (continuous_fst (X := Absolute) (Y := Absolute))
  have h2 := hu.comp_continuous (continuous_snd (X := Absolute) (Y := Absolute))
  have h3 := hu.comp_continuous (continuous_mul : Continuous fun a : Absolute × Absolute => a.1*a.2)
  exact (h1.comp₂ h2 (fun a b => L.sec a * L.sec b)).comp₂ h3 (fun x y => L.z (x*(L.sec y)⁻¹))

theorem class_eq (hz : IsPrimitiveRoot z p) {u v : Absolute →* Q}
    (hu : IsLocallyConstant u) (hv : IsLocallyConstant v)
    (a : rootGroup z → Omega) (ha : IsLocallyConstant a) (hn : ∀ g, a g ≠ 0)
    (he : ∀ g h : rootGroup z,
      z ^ (L.factor u g h).val * a (g*h) = a g * g.val (a h) * z ^ (L.factor v g h).val) :
    L.classOf u = L.classOf v := by
  let c (g h : Absolute) := L.factor u g h - L.factor v g h
  have hc : Cocycle c := by
    obtain ⟨hl,hr,hm⟩ := L.factor_cocycle u
    obtain ⟨hl',hr',hm'⟩ := L.factor_cocycle v
    refine ⟨fun g => by simp [c,hl,hl'],fun g => by simp [c,hr,hr'],fun g h i => ?_⟩
    unfold c
    linear_combination (norm := abel) hm g h i - hm' g h i
  obtain ⟨b,hb,he'⟩ := reduce_scalar (root_open z) hz (fun g => g.property)
    (fun g h => L.factor u g h) (fun g h => L.factor v g h) a ha hn he
  obtain ⟨f,hf⟩ := root_index hz
  have hf' : (Fintype.card (Absolute ⧸ rootGroup z) : ZMod p) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact fun h => hf.not_ge (Nat.le_of_dvd Fintype.card_pos h)
  obtain ⟨w,hw,hc'⟩ := transfer_scalar (root_open z) hf' c hc
    ((L.lc_factor hu).comp₂ (L.lc_factor hv) (· - ·)) b hb he'
  apply sub_eq_zero.mp
  unfold classOf obstruction
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨w,hw,hc'⟩

end Layer
end PrimeLift

/- # Matrix models of the restricted absolute obstruction -/

namespace PrimeLift.Layer
open CrossedMatrices
variable {p n : ℕ} [Fact p.Prime] {z : Omega}
    {P Q : Type} [Group P] [Group Q] (L : Layer p P Q)

noncomputable def absoluteMultiplier (hz : IsPrimitiveRoot z p) (u : Absolute →* Q) :=
  L.multiplier (u.comp (rootGroup z).subtype) hz (fun g => g.property)

def HasTable (hz : IsPrimitiveRoot z p) (C : Code (Fin n) Omega) (u : Absolute →* Q) : Prop :=
  IsLocallyConstant u ∧
    ∃ (R : Projective (L.absoluteMultiplier hz u) (Fin n)) (b : MatBasis (Fin n) Omega),
      IsLocallyConstant R.T ∧ (∀ i, R.Fixed (b i)) ∧ table b = C

theorem unique_class (hz : IsPrimitiveRoot z p) (hn : 0 < n)
    {C : Code (Fin n) Omega} {u v : Absolute →* Q}
    (h : L.HasTable hz C u) (k : L.HasTable hz C v) :
    L.classOf u = L.classOf v := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hu,R,b,lr,hb,hb'⟩ := h
  obtain ⟨hv,S,w,ls,hw,hw'⟩ := k
  obtain ⟨a,ha,hne,he⟩ := R.compare_tables S b w hb hw lr ls
    (fun x => (lc_omega x).comp_continuous continuous_subtype_val) (hb'.trans hw'.symm)
  exact L.class_eq hz hu hv a ha hne he

noncomputable def candidates (hz : IsPrimitiveRoot z p) (d : ℕ) : Set (Defect p Absolute) :=
  ⋃ n ∈ Set.Iic d, ⋃ C ∈ possibilities d n p z,
    {x | 0 < n ∧ ∃ u, L.HasTable hz C u ∧ x = L.classOf u}

theorem candidates_finite (hz : IsPrimitiveRoot z p) (d : ℕ) :
    (L.candidates hz d).Finite := by
  apply (Set.finite_Iic _).biUnion
  intro n hn
  apply (possibilities_finite _ _ _ _).biUnion
  intro C _
  apply Set.Subsingleton.finite
  rintro a ⟨h,u,hu,rfl⟩ b ⟨_,v,hv,rfl⟩
  exact L.unique_class hz h hu hv

end PrimeLift.Layer

/- # Restriction of matrix models and extension of scalars -/

namespace CrossedMatrices.Projective
open Matrix
variable {G H E F I : Type} [Group G] [Group H] [Field E] [Field F]
    [MulSemiringAction H E] [MulSemiringAction G F] [TopologicalSpace G]
    [Fintype I] [DecidableEq I] {c : Multiplier H E} {d : Multiplier G F}

theorem pull (R : Projective c I) (ρ : G →* H) (ι : E →+* F)
    (hρ : IsLocallyConstant ρ) (he : ∀ g x, ι (ρ g • x) = g • ι x)
    (hc : ∀ g h, ι (c.val (ρ g) (ρ h)) = d.val g h) :
    ∃ S : Projective d I, IsLocallyConstant S.T ∧
      ∀ X, R.Fixed X → S.Fixed (ι.mapMatrix X) := by
  have hm (g : G) (X : Matrix I I E) : ι.mapMatrix (ρ g • X) = g • ι.mapMatrix X :=
    Matrix.ext (fun i j => he g (X i j))
  let S : Projective d I := {
    T := fun g => ι.mapMatrix (R.T (ρ g))
    one := by rw [map_one,R.one,map_one]
    mul := by
      intro g h
      rw [← hm,← map_mul,R.mul,map_scale,hc,map_mul ρ] }
  refine ⟨S,hρ.comp (fun h => ι.mapMatrix (R.T h)),?_⟩
  intro X hX g
  change ι.mapMatrix (R.T (ρ g)) * (g • ι.mapMatrix X) = ι.mapMatrix X * ι.mapMatrix (R.T (ρ g))
  rw [← hm,← map_mul,hX, map_mul]

end CrossedMatrices.Projective

/- # A uniformly bounded trace table for a good finite descent -/

namespace PrimeLift.Layer
open CrossedMatrices NumberField
open scoped ComplexConjugate
variable {E P Q : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Group P] [Group Q] {p d : ℕ} [Fact p.Prime] (L : Layer p P Q)

theorem finite_model (e : Omega →+* ℂ) (ι : E →+* Omega)
    (ρ : Absolute →* Gal(E/ℚ)) (hρ : IsLocallyConstant ρ)
    (he : ∀ g x, ι (ρ g x) = g (ι x))
    (w : E) (hz : IsPrimitiveRoot (ι w) p)
    (hreal : conj (e (ι w)) = e (ι w) → ∀ x, conj (e (ι x)) = e (ι x))
    (U : Gal(E/ℚ) →* Q) (hd : Nat.card Gal(E/ℚ) ≤ d)
    (hgood : ∀ q : Nat.Primes, q.val ≠ p → ∀ f : 𝓞 E →+* Residue q, Local L U f) :
    L.classOf (U.comp ρ) ∈ L.candidates hz (d+p) := by
  have hw := hz.of_map_of_injective ι.injective
  obtain ⟨a,ha⟩ := absolute_conjugation e
  have hc (x : E) : e (ι (ρ a x)) = conj (e (ι x)) := by rw [he,ha]
  have hm : ρ a w = w → ρ a = 1 := by
    intro h
    apply AlgEquiv.ext
    intro x
    apply ι.injective
    apply e.injective
    rw [hc,hreal (by rw [← hc,h])]
    rfl
  obtain ⟨r,⟨W⟩⟩ := arch_exists (e := e.comp ι) hw (ρ a) hc hm
  let H := cycloFix w
  let c := L.multiplier (U.comp H.subtype) hw fixes_root
  obtain ⟨n,hn,hn',R,hR⟩ := minimal c
  have hd' := hd.trans (Nat.le_add_right d p)
  have hn'' := hn'.trans ((Nat.card_le_card_of_injective H.subtype H.subtype_injective).trans hd')
  obtain ⟨B,hB,hF⟩ := table_mem W ι R hw hd' hn hR
    (L.controlled U hw (Nat.le_add_left p d) hgood R)
  let s : rootGroup (ι w) →* H :=
    (ρ.comp (rootGroup (ι w)).subtype).codRestrict H (by
      intro g
      show ρ g.val w = w
      exact ι.injective ((he _ _).trans g.property))
  have hs : IsLocallyConstant s := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(hρ.comp_continuous (continuous_subtype_val (p := (· ∈ rootGroup (ι w))))).eventually_eq g]
      with h hh
    exact Subtype.ext hh
  obtain ⟨S,hS,hX⟩ := R.pull (d := L.absoluteMultiplier hz (U.comp ρ)) s ι hs
    (fun g x => he g x) (by
      intro g h
      change ι (w ^ (L.factor (U.comp H.subtype) (s g) (s h)).val) =
        ι w ^ (L.factor ((U.comp ρ).comp (rootGroup (ι w)).subtype) g h).val
      rw [map_pow]
      simp only [factor,err,Function.comp_apply,map_mul]
      rfl)
  refine Set.mem_iUnion₂.mpr ⟨n,hn'',Set.mem_iUnion₂.mpr ⟨_,hB,hn,U.comp ρ,?_,rfl⟩⟩
  refine ⟨hρ.comp U,S,B,hS,?_,rfl⟩
  intro i
  obtain ⟨X,hx,hi⟩ := hF i
  rw [hi]
  exact hX X hx

end PrimeLift.Layer

/- # Every finite p-group occurs as a Galois group over the rationals -/

namespace PrimeLift
open NumberField IntermediateField

variable (p : ℕ) [Fact p.Prime]

open scoped ComplexConjugate

theorem abstract_model {P Q E : Type} [Group P] [Group Q] [Field E] [NumberField E]
    [alg : Algebra ℚ E] [IsGalois ℚ E] {d : ℕ} (L : Layer p P Q)
    (e : Omega →+* ℂ) (ι : E →+* Omega)
    (ρ : Absolute →* Gal(E/ℚ)) (hρ : IsLocallyConstant ρ)
    (he : ∀ g x, ι (ρ g x) = g (ι x))
    (w : E) (hz : IsPrimitiveRoot (ι w) p)
    (hreal : conj (e (ι w)) = e (ι w) → ∀ x, conj (e (ι x)) = e (ι x))
    (U : Gal(E/ℚ) →* Q) (hd : Nat.card Gal(E/ℚ) ≤ d)
    (hgood : ∀ q : Nat.Primes, q.val ≠ p → ∀ f : 𝓞 E →+* Residue q, Local L U f) :
    L.classOf (U.comp ρ) ∈ L.candidates hz (d+p) := by
  have ha : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  exact L.finite_model e ι ρ hρ he w hz hreal U hd hgood

theorem finite_arithmetic : FiniteArithmetic p := by
  intro P Q _ _ _ _ L d z e hz
  refine ⟨_,L.candidates_finite hz (d+p),?_⟩
  intro E _ _ U hd hw hreal hg
  let : NumberField E := NumberField.of_module_finite ℚ E
  let w : E := ⟨z,hw⟩
  exact abstract_model p L e (algebraMap E Omega) (restrict E) (lc_restrict E)
    (fun g x => AlgEquiv.restrictNormalHom_apply E g x) w hz hreal U hd hg

theorem all_p_groups (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    InverseGalois.IsRealizable ℚ G :=
  arithmetic_p_groups (finite_arithmetic p) G hG

end PrimeLift

/- # A nilpotent direct factor independent of any fixed finite extension -/

namespace PrimeLift
open InverseGalois

def Independent (G : Type) [Group G] : Prop :=
  ∀ (B : Type) [Group B] [Finite B] (f : Absolute →* B), IsLocallyConstant f →
    ∃ ρ : Absolute →* G, IsLocallyConstant ρ ∧ ∀ x, ∃ a, f a = 1 ∧ ρ a = x

variable {P Q : Type} [Group P] [Group Q]

theorem Independent.of_quotient (h : Independent P) (e : P →* Q) (he : Function.Surjective e) :
    Independent Q := by
  intro B _ _ f hf
  obtain ⟨ρ,hρ,ho⟩ := h B f hf
  refine ⟨e.comp ρ,hρ.comp e,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := he x
  obtain ⟨b,hb,hb'⟩ := ho a
  exact ⟨b,hb,congrArg e hb'⟩

theorem Independent.realize (h : Independent P) : IsRealizable ℚ P := by
  obtain ⟨ρ,hρ,ho⟩ := h (Fin 1 → Multiplicative (ZMod 2)) 1 IsLocallyConstant.one
  exact by_quotient ρ hρ fun x => (ho x).imp fun _ h => h.2

variable {p : ℕ} [Fact p.Prime] [Finite P]

omit [Fact p.Prime] in
theorem independent_system (h : System (places p) P) : Independent P := by
  classical
  intro B _ _ f hf
  let : Fintype P := Fintype.ofFinite _
  let S := {q : Nat.Primes | ∃ g, Inert q g ∧ f g ≠ f 1}
  let s := (finite_ramification f hf).toFinset
  obtain ⟨C,_,⟨c⟩,hs⟩ := h
  let n := Fintype.card P + s.card
  obtain ⟨M,w,hw,ha⟩ := hs n
  let j (i : Fin n) := (M.atPrime i c).val
  have hj : Function.Injective j := fun i k he => (M.inj i c k c (Subtype.ext he)).1
  let t := s.preimage j hj.injOn
  have ht : t.card ≤ s.card := by unfold t; rw [Finset.card_preimage]; exact Finset.card_filter_le _ _
  have hc : Fintype.card P ≤ Fintype.card (↥tᶜ) := by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    unfold n
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let i (a : P) := (e a).val
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  let x := Function.invFun i
  refine ⟨(value x).comp w,hw.comp (value x),fun a => ⟨tau (j (i a)),?_,?_⟩⟩
  · rw [← map_one f]
    by_contra hn
    have hmem : j (i a) ∈ s := (finite_ramification f hf).mem_toFinset.mpr
      ⟨_,tau_inert _,hn⟩
    exact Finset.mem_compl.mp (e a).property (Finset.mem_preimage.mpr hmem)
  · change value x (w ((places p).inertia (M.atPrime (i a) c))) = _
    rw [ha.1.1,value_letter]
    exact Function.leftInverse_invFun hi a

theorem independent_p (hP : IsPGroup p P) : Independent P := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hP
  have he (x : P) : x ^ (p^k) = 1 := by rw [← hk]; exact pow_card_eq_one'
  have hs := (tame p).build (finite_defects (finite_arithmetic p)) k P hP he
  exact (independent_system hs).of_quotient (MonoidHom.fst _ _) (fun a => ⟨(a,1),rfl⟩)

end PrimeLift

/- # Products of independently realizable groups and the nilpotent case -/

namespace PrimeLift
open InverseGalois

theorem Independent.pi {I : Type} [Finite I] {P : I → Type} [∀ i, Group (P i)]
    [∀ i, Finite (P i)] (h : ∀ i, Independent (P i)) : Independent (∀ i, P i) := by
  classical
  intro B _ _ f hf
  let : Fintype I := Fintype.ofFinite _
  have build (s : Finset I) : ∃ ρ : ∀ i, Absolute →* P i, (∀ i, IsLocallyConstant (ρ i)) ∧
      ∀ x : ∀ i, P i, ∃ a, f a = 1 ∧ ∀ i ∈ s, ρ i a = x i := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1,fun _ => IsLocallyConstant.one,
        fun _ => ⟨1,map_one f,fun i hi => (Finset.notMem_empty _ hi).elim⟩⟩
    | @insert i s hi ih =>
      obtain ⟨ρ,hρ,ho⟩ := ih
      have hπ : IsLocallyConstant (MonoidHom.pi ρ) := by
        apply (IsLocallyConstant.iff_eventually_eq _).mpr
        intro g
        exact (Filter.eventually_all.mpr fun i => (hρ i).eventually_eq g).mono fun _ a => funext a
      obtain ⟨w,hw,hx⟩ := h i _ (f.prod (MonoidHom.pi ρ)) (hf.comp₂ hπ Prod.mk)
      refine ⟨Function.update ρ i w,?_,fun x => ?_⟩
      · intro j
        by_cases hh : j = i
        · subst j; rw [Function.update_self]; exact hw
        · rw [Function.update_of_ne hh]; exact hρ _
      obtain ⟨a,ha,he⟩ := ho x
      obtain ⟨b,hb,hb'⟩ := hx ((w a)⁻¹ * x i)
      have hb1 : f b = 1 := congrArg Prod.fst hb
      have hb2 (j) : ρ j b = 1 := congrFun (congrArg Prod.snd hb) j
      refine ⟨a*b,by rw [map_mul,ha,hb1,one_mul],fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [Function.update_self,map_mul,hb',mul_inv_cancel_left]
      · rw [Function.update_of_ne (show j ≠ i from fun hh => hi (hh ▸ hj)),
          map_mul,hb2,mul_one,he j hj]
  obtain ⟨ρ,hρ,ho⟩ := build Finset.univ
  refine ⟨MonoidHom.pi ρ,?_,fun x => ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    exact (Filter.eventually_all.mpr fun i => (hρ i).eventually_eq g).mono fun _ a => funext a
  · obtain ⟨a,ha,he⟩ := ho x
    exact ⟨a,ha,funext fun i => he i (Finset.mem_univ _)⟩

theorem independent_nilpotent (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    Independent G := by
  let e := Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)
  refine Independent.of_quotient ?_ e.toMonoidHom e.surjective
  apply Independent.pi
  intro p
  let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact Independent.pi fun P => independent_p P.isPGroup'

theorem nilpotent (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    IsRealizable ℚ G := by
  obtain ⟨S,_,_,⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_,0} G
  let : Group.IsNilpotent S := Group.nilpotent_of_mulEquiv e
  obtain ⟨ρ,hρ,ho⟩ := independent_nilpotent S (Multiplicative (ZMod 2)) 1 IsLocallyConstant.one
  exact by_quotient (e.symm.toMonoidHom.comp ρ) (hρ.comp e.symm)
    (e.symm.surjective.comp fun x => (ho x).imp fun _ h => h.2)

end PrimeLift

/- # Extending a central character over the preimage of a cyclic subgroup -/

namespace PrimeLift.Layer
open CrossedMatrices
variable {K P Q : Type} [Field K] [Group P] [Group Q] {p : ℕ} [hp : Fact p.Prime]
    (L : Layer p P Q) {z : K}

omit hp in
theorem commute_above {a x : P} (hx : L.π x ∈ Subgroup.zpowers (L.π a)) :
    Commute x a := by
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h : L.π (x / a^n) = 1 := by rw [map_div,map_zpow,hn,div_eq_one]
  have ht : Commute (x/a^n) a := L.central _ _ h
  exact (div_mul_cancel x (a^n)) ▸ ht.mul_left ((Commute.refl a).zpow_left n)

omit hp in
theorem cyclic_commute {q : Q} {x y : P} (hx : L.π x ∈ Subgroup.zpowers q)
    (hy : L.π y ∈ Subgroup.zpowers q) : x*y = y*x := by
  obtain ⟨a,rfl⟩ := L.onto q
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hy
  have h : L.π (y / a^n) = 1 := by rw [map_div,map_zpow,hn,div_eq_one]
  have ht : Commute (y/a^n) x := L.central _ _ h
  have he := ht.symm.mul_right ((L.commute_above hx).zpow_right n)
  rw [div_mul_cancel] at he
  exact he.eq

variable [Finite P] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity K m]

theorem extend_character (hz : IsPrimitiveRoot z p) (hm : ∀ x : P, x ^ m = 1) (q : Q) :
    ∃ χ : (Subgroup.zpowers q).comap L.π →* Kˣ, ∀ x, L.π x.val = 1 →
      (χ x : K) = z ^ (L.z x.val).val := by
  let A := (Subgroup.zpowers q).comap L.π
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (L.cyclic_commute x.property y.property) }
  let B := L.π.ker.subgroupOf A
  have hd : Monoid.exponent A ∣ m :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => Subtype.ext (hm x.val))
  let : HasEnoughRootsOfUnity K (Monoid.exponent A) := HasEnoughRootsOfUnity.of_dvd K hd
  let f : B →* Kˣ := {
    toFun x := Units.mk0 (z ^ (L.z x.val.val).val) (pow_ne_zero _ (hz.ne_zero hp.out.ne_zero))
    map_one' := Units.ext (by change z ^ (L.z 1).val = 1; rw [L.zero,ZMod.val_zero,pow_zero])
    map_mul' x y := Units.ext (by
      change z ^ (L.z (x.val.val*y.val.val)).val = z ^ (L.z x.val.val).val * z ^ (L.z y.val.val).val
      rw [L.add x.val.val y.val.val x.property y.property,pow_add hz]) }
  obtain ⟨χ,hχ⟩ := MonoidHom.domRestrict_surjective K B f
  exact ⟨χ,fun x hx => congrArg Units.val (DFunLike.congr_fun hχ (⟨x,hx⟩ : B))⟩

variable {G E I : Type} [Group G] [Field E] [MulSemiringAction G E] [Finite G]
    [FaithfulSMul G E] [Fintype I] [DecidableEq I]

theorem cyclic_split (hz : IsPrimitiveRoot z p) (hm : ∀ x : P, x ^ m = 1)
    (ι : K →+* E) (hs : ∀ g : G, ∀ a : K, g • ι a = ι a)
    (U : G →* Q) (R : Projective (L.multiplier U (hz.map_of_injective ι.injective)
      (fun g => hs g z)) I) (D : Subgroup G) (q : Q)
    (hd : ∀ g : D, U g ∈ Subgroup.zpowers q) : R.TrivialAt D := by
  obtain ⟨χ,hχ⟩ := L.extend_character hz hm q
  let t : D → (Subgroup.zpowers q).comap L.π :=
    fun g => ⟨L.sec (U g),by rw [Subgroup.mem_comap,L.sec_spec]; exact hd g⟩
  have ht : t 1 = 1 := Subtype.ext (by simp [t])
  refine R.trivialize D (fun g => ι ((χ (t g))⁻¹ : Kˣ)) (by simp [ht]) ?_
  intro g h
  have he : L.π ((t g * t h * (t (g*h))⁻¹).val) = 1 := by simp [t]
  have hf : (χ (t g * t h * (t (g*h))⁻¹) : K) = z ^ (L.factor U g h).val := hχ _ he
  change ι _ * (g.val • ι _) * ι z ^ (L.factor U g h).val = _
  rw [hs,← map_pow,← hf,← map_mul,← map_mul]
  apply congrArg ι
  rw [← Units.val_mul,← Units.val_mul,map_mul,map_mul,map_inv]
  congr 1
  simp only [mul_assoc,← mul_inv]
  group

end PrimeLift.Layer

/- # Trace bounds relative to a fixed totally complex base field -/

namespace CrossedMatrices.Relative
open PrimeLift NumberField
open scoped ComplexConjugate
variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
  [IsGalois ℚ E] [Algebra K E] [IsScalarTower ℚ K E]

noncomputable def fixing (K E : Type) [Field K] [Field E] [Algebra K E] [NumberField E] :=
  MulAction.stabilizer Gal(E/ℚ) (algebraMap K E : K → E)

omit [NumberField K] [IsGalois ℚ E] [IsScalarTower ℚ K E] in
theorem over_iff {g : Gal(E/ℚ)} :
    g ∈ fixing K E ↔ ∀ x : K, g (algebraMap K E x) = algebraMap K E x :=
  funext_iff

theorem arch [IsTotallyComplex K] (e : E →+* ℂ)
    (c : Gal(E/ℚ)) (hc : ∀ x, e (c x) = conj (e x)) :
    ∃ r, Nonempty (Arch (fixing K E) e r) := by
  have h2 : c*c = 1 := by
    ext x
    apply e.injective
    change e (c (c x)) = e x
    rw [hc,hc,starRingEnd_self_apply]
  let a := (algebraMap K E : K → E)
  have hf (g : Gal(E/ℚ)) (h : c • g • a = g • a) : c = 1 := by
    apply False.elim
    let φ := (e.comp g.toRingEquiv.toRingHom).comp (algebraMap K E)
    apply IsTotallyComplex.complexEmbedding_not_isReal φ
    apply ComplexEmbedding.isReal_iff.mpr
    ext x : 1
    change conj (e (g (a x))) = e (g (a x))
    rw [← hc,show c (g (a x)) = g (a x) from congrFun h x]
  obtain ⟨r,t,τ,ht,hp,hi,he⟩ := paired_choice a c h2 hf
  refine ⟨r,⟨t,τ,ht,fun j x => ?_,split_bijective a t hi he⟩⟩
  rw [hp]; exact hc _

theorem compare (e f : E →+* ℂ) : ∃ g : Gal(E/ℚ), ∀ a, e (g a) = f a := by
  let : Algebra E ℂ := e.toAlgebra
  let : IsScalarTower ℚ E ℂ := IsScalarTower.of_algebraMap_eq (by
    intro a; change _ = e (algebraMap ℚ E a); simp)
  let g := f.toRatAlgHom.restrictNormal' E
  exact ⟨g,fun x => f.toRatAlgHom.restrictNormal_commutes E x⟩

omit [IsGalois ℚ E] [IsScalarTower ℚ K E] in
theorem extend (φ : K →+* ℂ) : ∃ f : E →+* ℂ, ∀ a, f (algebraMap K E a) = φ a := by
  let : Algebra K ℂ := φ.toAlgebra
  let f : E →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom,f.commutes⟩

def palette {F : Type} [Field F] (j : K →+* F) (C : ℝ) : Set F :=
  j '' {x | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ C}

theorem palette_finite {F : Type} [Field F] (j : K →+* F) (C : ℝ) :
    (palette j C).Finite := (Embeddings.finite_of_norm_le K ℂ C).image _

theorem palette_mem {F : Type} [Field F] (e : E →+* ℂ) (ι : E →+* F)
    (j : K →+* F) (hj : ∀ a, ι (algebraMap K E a) = j a) {x : E} {C : ℝ}
    (hx : x ∈ whole E) (h : ∀ g : fixing K E, g • x = x)
    (hC : ∀ g : Gal(E/ℚ), ‖e (g x)‖ ≤ C) : ι x ∈ palette j C := by
  let : IsGalois K E := IsGalois.tower_top_of_isGalois ℚ K E
  obtain ⟨y,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr
    (fun σ => h ⟨σ.restrictScalars ℚ,over_iff.mpr σ.commutes⟩)
  refine ⟨y,⟨IsIntegral.tower_bot (algebraMap K E).injective ?_,?_⟩,(hj y).symm⟩
  · obtain ⟨a,ha⟩ := hx
    rw [← ha]
    exact a.property
  · intro φ
    obtain ⟨f,hf⟩ := extend (E := E) φ
    obtain ⟨g,hg⟩ := compare e f
    rw [← hf,← hg]
    exact hC g

end CrossedMatrices.Relative

/- # Finitely many trace tables suffice for all the bounded models -/

namespace CrossedMatrices.Relative
open NumberField Matrix PrimeLift
variable {K F : Type} [Field K] [NumberField K] [Field F]

noncomputable def possibilities (d n : ℕ) (j : K →+* F) : Set (Code (Fin n) F) :=
  ⋃ m ∈ Set.Iic (d * (n*n)),
    let C := entryBound d n m
    let D := (n : ℝ)*(C*C)
    codeSet (Fin n) (palette j (n*D)) (palette j (n*(n*(D*C))))

theorem possibilities_finite (d n : ℕ) (j : K →+* F) : (possibilities d n j).Finite :=
  (Set.finite_Iic _).biUnion fun _ _ =>
    codeSet_finite (palette_finite _ _) (palette_finite _ _)

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E] [IsScalarTower ℚ K E]
    {e : E →+* ℂ} {r n d : ℕ}
    {c : Multiplier (fixing K E) E}

theorem table_mem (W : Arch (fixing K E) e r) (ι : E →+* F)
    (R : Projective c (Fin n)) (j : K →+* F) (hj : ∀ a, ι (algebraMap K E a) = j a)
    (h : Nat.card Gal(E/ℚ) ≤ d) (hn : 0 < n) (hd : R.DivisionFixed)
    (hc : R.Controlled d) :
    ∃ B : MatBasis (Fin n) F,
      table B ∈ possibilities d n j ∧
      ∀ i, ∃ X, R.Fixed X ∧ B i = ι.mapMatrix X := by
  obtain ⟨m,O,b,hm,hO,hb,hb'⟩ := basis_short W R h hn hd hc
  obtain ⟨B,hB⟩ := basis_extension ι b
  have he (i) : W.Small (b i) (entryBound d n m) := hb' i
  have ht {X} (hx : X ∈ O) {C : ℝ} (hs : W.Small X C) :
      ι X.trace ∈ palette j (n*C) := by
    have hf := R.fixed_trace (hO.fixed _ hx)
    exact palette_mem e ι j hj (hO.integral _ hx) hf (hs.trace hf)
  refine ⟨B,Set.mem_iUnion₂.mpr ⟨m,hm,?_⟩,fun i => ⟨_,hO.fixed _ (hb i),hB i⟩⟩
  constructor
  · intro i j
    rw [lift_product ι b B hB]
    exact ht (O.mul_mem (hb i) (hb j)) ((he i).mul (he j))
  · intro i j k
    rw [lift_triple ι b B hB]
    exact ht (O.mul_mem (O.mul_mem (hb i) (hb j)) (hb k)) (((he i).mul (he j)).mul (he k))

end CrossedMatrices.Relative

/- # Relative good-reduction test for a cyclic local image -/

namespace CrossedMatrices.Relative
open PrimeLift NumberField
variable {K E P Q I : Type} [Field K] [Field E] [NumberField E] [Algebra K E]
  [Group P] [Group Q] [Fintype I] [DecidableEq I] {p : ℕ} [hp : Fact p.Prime] {z : K}

def Good (U : fixing K E →* Q) (d : ℕ) : Prop :=
  ∀ v : Place E, Large v d → ¬ Unramified v →
    (∀ g : Gal(E/ℚ), inertial v g → g ∈ fixing K E) ∧
      ∃ q, ∀ g : decomposition v (fixing K E), U g ∈ Subgroup.zpowers q

theorem fixed (g : fixing K E) (x : K) :
    g • algebraMap K E x = algebraMap K E x := over_iff.mp g.property x

theorem controlled [Finite P] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity K m]
    (L : Layer p P Q) (U : fixing K E →* Q) (hz : IsPrimitiveRoot z p)
    (hm : ∀ x : P, x ^ m = 1) {d : ℕ} (h : Good U d)
    (R : Projective (L.multiplier U (hz.map_of_injective (algebraMap K E).injective)
      (fun g => fixed g z)) I) : R.Controlled d := by
  constructor
  · intro g k v
    let a := (L.factor U g k).val
    have hw := hz.map_of_injective (algebraMap K E).injective
    let w := algebraMap K E z
    have hi := (hw.isIntegral hp.out.pos).pow a
    have hu : (w^a)⁻¹ ^ p = 1 := by rw [inv_pow,pow_right_comm,hw.pow_eq_one,one_pow,inv_one]
    exact ⟨local_of_integral v hi,local_of_integral v (IsIntegral.of_pow hp.out.pos
      (by change IsIntegral ℤ ((w^a)⁻¹ ^ p); rw [hu]; exact isIntegral_one))⟩
  · intro v hv hr
    obtain ⟨hs,q,hq⟩ := h v hv hr
    exact ⟨hs,L.cyclic_split hz hm (algebraMap K E) fixed U R _ q hq⟩

end CrossedMatrices.Relative

/- # Matrix models of the restricted absolute obstruction -/

namespace PrimeLift
open CrossedMatrices NumberField
noncomputable abbrev baseGroup (K : FieldPart) := K.fixingSubgroup

theorem base_fixed {K : FieldPart} (g : baseGroup K) (x : K) :
    g.val x.val = x.val := (K.mem_fixingSubgroup_iff _).mp g.property x.val x.property

namespace Layer
variable {p n : ℕ} [Fact p.Prime] {K : FieldPart} [NumberField K] {z : K}
    {P Q : Type} [Group P] [Group Q] (L : Layer p P Q)

noncomputable def relClass {N : Type} [Group N] [TopologicalSpace N] (u : N →* Q) :=
  obstruction L.z (L.sec ∘ u)

noncomputable def relativeMultiplier (hz : IsPrimitiveRoot z p) (u : baseGroup K →* Q) :=
  L.multiplier u (hz.map_of_injective (algebraMap K Omega).injective) (fun g => base_fixed g z)

def HasRelativeTable (hz : IsPrimitiveRoot z p) (C : Code (Fin n) Omega) (u : baseGroup K →* Q) : Prop :=
  IsLocallyConstant u ∧
    ∃ (R : Projective (L.relativeMultiplier hz u) (Fin n)) (b : MatBasis (Fin n) Omega),
      IsLocallyConstant R.T ∧ (∀ i, R.Fixed (b i)) ∧ table b = C

theorem relative_unique (hz : IsPrimitiveRoot z p) (hn : 0 < n)
    {C : Code (Fin n) Omega} {u v : baseGroup K →* Q}
    (h : L.HasRelativeTable hz C u) (k : L.HasRelativeTable hz C v) :
    L.relClass u = L.relClass v := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hu,R,b,lr,hb,hb'⟩ := h
  obtain ⟨hv,S,w,ls,hw,hw'⟩ := k
  obtain ⟨a,ha,hne,he⟩ := R.compare_tables S b w hb hw lr ls
    (fun x => (lc_omega x).comp_continuous continuous_subtype_val) (hb'.trans hw'.symm)
  obtain ⟨w,hw,hc⟩ := reduce_scalar (H := baseGroup K) K.fixingSubgroup_isOpen
    (hz.map_of_injective (algebraMap K Omega).injective) (fun g => base_fixed g z)
    (L.factor u) (L.factor v) a ha hne he
  apply sub_eq_zero.mp
  unfold relClass obstruction
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨w,hw,hc⟩

noncomputable def relativeCandidates (hz : IsPrimitiveRoot z p) (d : ℕ) : Set (Defect p (baseGroup K)) :=
  ⋃ n ∈ Set.Iic d, ⋃ C ∈ Relative.possibilities d n (algebraMap K Omega),
    {x | 0 < n ∧ ∃ u, L.HasRelativeTable hz C u ∧ x = L.relClass u}

theorem relativeCandidates_finite (hz : IsPrimitiveRoot z p) (d : ℕ) :
    (L.relativeCandidates hz d).Finite := by
  apply (Set.finite_Iic _).biUnion
  intro n hn
  apply (Relative.possibilities_finite _ _ _).biUnion
  intro C _
  apply Set.Subsingleton.finite
  rintro a ⟨h,u,hu,rfl⟩ b ⟨_,v,hv,rfl⟩
  exact L.relative_unique hz h hu hv

end Layer
end PrimeLift

/- # Finite trace table for a relative obstruction -/

namespace PrimeLift.Layer
open CrossedMatrices NumberField
open scoped ComplexConjugate

variable {K : FieldPart} [NumberField K] [IsTotallyComplex K]
    {E P Q : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E]
    [IsScalarTower ℚ K E] [Group P] [Group Q] [Finite P] {p d : ℕ} [Fact p.Prime]
    {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity K m] (L : Layer p P Q)

theorem relative_model (ι : E →+* Omega) (hj : ∀ a : K, ι (algebraMap K E a) = a.val)
    (s : baseGroup K →* Relative.fixing K E) (hs : IsLocallyConstant s)
    (he : ∀ g x, ι ((s g).val x) = g.val (ι x))
    {z : K} (hz : IsPrimitiveRoot z p) (hm : ∀ x : P, x^m = 1)
    (U : Relative.fixing K E →* Q) (hd : Nat.card Gal(E/ℚ) ≤ d)
    (hgood : Relative.Good U d) :
    L.relClass (U.comp s) ∈ L.relativeCandidates hz d := by
  let e := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a,ha⟩ := Relative.compare e ((starRingEnd ℂ).comp e)
  obtain ⟨r,⟨W⟩⟩ := Relative.arch (K := K) e a ha
  let c := L.multiplier U (hz.map_of_injective (algebraMap K E).injective)
    (fun g => Relative.fixed g z)
  obtain ⟨n,hn,hn',R,hR⟩ := minimal c
  let H := Relative.fixing K E
  have hn'' := hn'.trans ((Nat.card_le_card_of_injective H.subtype H.subtype_injective).trans hd)
  obtain ⟨B,hB,hF⟩ := Relative.table_mem W ι R (algebraMap K Omega) hj hd hn hR
    (Relative.controlled L U hz hm hgood R)
  obtain ⟨S,hS,hX⟩ := R.pull (d := L.relativeMultiplier hz (U.comp s)) s ι hs he (by
    intro g h
    change ι (algebraMap K E z ^ (L.factor U (s g) (s h)).val) =
      z.val ^ (L.factor (U.comp s) g h).val
    rw [map_pow,hj]
    simp only [factor,err,Function.comp_apply,map_mul]
    rfl)
  refine Set.mem_iUnion₂.mpr ⟨n,hn'',Set.mem_iUnion₂.mpr ⟨_,hB,hn,U.comp s,?_,rfl⟩⟩
  refine ⟨hs.comp U,S,B,hS,?_,rfl⟩
  intro i
  obtain ⟨X,hx,hi⟩ := hF i
  rw [hi]
  exact hX X hx

end PrimeLift.Layer

/- # Induction of a locally constant map from an open normal subgroup -/

namespace PrimeLift
variable {G H Q : Type} [Group G] [Group H] [Group Q] [TopologicalSpace G]

structure Section (N : Subgroup G) (r : G →* H) where
  ker : ∀ g : G, g ∈ N ↔ r g = 1
  lc : IsLocallyConstant r
  t : H → G
  one : t 1 = 1
  spec : ∀ h, r (t h) = h

namespace Section
variable {N : Subgroup G} {r : G →* H} (T : Section N r)

theorem exists_of_surj (hk : ∀ g, g ∈ N ↔ r g = 1)
    (hl : IsLocallyConstant r) (h : Function.Surjective r) : Nonempty (Section N r) := by
  classical
  choose f hf using h
  exact ⟨hk,hl,fun a => if a = 1 then 1 else f a,by simp,
    fun a => by split <;> simp_all⟩

def delta (g : G) (h : H) : N :=
  ⟨(T.t h)⁻¹ * g * T.t ((r g)⁻¹ * h), (T.ker _).mpr (by
    rw [map_mul,map_mul,map_inv,T.spec,T.spec]
    group)⟩

theorem delta_mul (a b : G) (h : H) :
    T.delta (a*b) h = T.delta a h * T.delta b ((r a)⁻¹ * h) := by
  apply Subtype.ext
  simp only [delta,Subgroup.coe_mul,map_mul,mul_inv_rev,mul_assoc]
  group

@[simp] theorem delta_one (h : H) : T.delta 1 h = 1 := by
  apply Subtype.ext
  simp [delta]

theorem delta_mem (g : N) (h : H) :
    (T.delta g h).val = (T.t h)⁻¹ * g.val * T.t h := by
  simp [delta,(T.ker _).mp g.property]

@[simp] theorem delta_at (g : N) : T.delta g 1 = g := by
  apply Subtype.ext
  rw [delta_mem,T.one,inv_one,one_mul,mul_one]

theorem delta_continuous [IsTopologicalGroup G] (h : H) :
    Continuous fun g : G => T.delta g h :=
  Continuous.subtype_mk ((continuous_const.mul continuous_id).mul
    (T.lc.comp (fun a => T.t (a⁻¹*h))).continuous) _

def shift (H Q : Type) [Group H] [Group Q] : H →* MulAut (H → Q) where
  toFun a := {
    toFun f h := f (a⁻¹ * h)
    invFun f h := f (a * h)
    left_inv f := funext fun h => by simp
    right_inv f := funext fun h => by simp
    map_mul' _ _ := rfl }
  map_one' := MulEquiv.ext fun f => funext fun h => by simp
  map_mul' a b := MulEquiv.ext fun f => funext fun h => by
    change f ((a*b)⁻¹*h) = f (b⁻¹*(a⁻¹*h))
    rw [mul_inv_rev,mul_assoc]

abbrev Wreath (H Q : Type) [Group H] [Group Q] :=
  SemidirectProduct (H → Q) H (shift H Q)

def induce (u : N →* Q) : G →* Wreath H Q where
  toFun g := ⟨fun h => u (T.delta g h), r g⟩
  map_one' := SemidirectProduct.ext (funext fun h => by
    change u (T.delta 1 h) = 1; rw [delta_one,map_one]) (map_one _)
  map_mul' a b := SemidirectProduct.ext (funext fun h => by
    change u (T.delta (a*b) h) = u (T.delta a h) * u (T.delta b ((r a)⁻¹*h))
    rw [delta_mul,map_mul]) (map_mul _ _ _)

theorem induce_lc [IsTopologicalGroup G] [Finite H] (u : N →* Q)
    (hu : IsLocallyConstant u) : IsLocallyConstant (T.induce u) :=
  (locally_constant_pi (f := fun g h => u (T.delta g h)) fun h =>
    hu.comp_continuous (T.delta_continuous h)).comp₂ T.lc SemidirectProduct.mk

theorem induce_left (u : N →* Q) (g : N) : (T.induce u g).left 1 = u g := by
  change u (T.delta g 1) = _
  rw [delta_at]

theorem induce_ker (u : N →* Q) (g : G) : T.induce u g = 1 ↔
    g ∈ N ∧ ∀ h, u (T.delta g h) = 1 := by
  constructor
  · intro h
    exact ⟨(T.ker _).mpr (congrArg SemidirectProduct.right h),
      fun a => congrFun (congrArg SemidirectProduct.left h) a⟩
  · rintro ⟨hg,ht⟩
    exact SemidirectProduct.ext (funext ht) ((T.ker g).mp hg)

end Section


noncomputable def baseSection (K : FieldPart) [FiniteDimensional ℚ K] [Normal ℚ K] :
    Section (baseGroup K) (restrict K) :=
  Classical.choice (Section.exists_of_surj (fun g => by
    rw [← MonoidHom.mem_ker,restrict,K.restrictNormalHom_ker])
    (lc_restrict K) (AlgEquiv.restrictNormalHom_surjective Omega))

end PrimeLift

/- # A finite Galois field for an induced homomorphism -/

namespace PrimeLift
open NumberField IntermediateField CrossedMatrices
variable {K E : FieldPart} [IsGalois ℚ K] [NumberField K]
    [IsGalois ℚ E] [NumberField E] {Q : Type} [Group Q]

instance Section.wreathFinite {H Q : Type} [Group H] [Group Q] [Finite H] [Finite Q] :
    Finite (Section.Wreath H Q) :=
  Finite.of_equiv ((H → Q) × H) SemidirectProduct.equivProd.symm

noncomputable def induced (u : baseGroup K →* Q) := (baseSection K).induce u

theorem induced_lc (u : baseGroup K →* Q) (h : IsLocallyConstant u) :
    IsLocallyConstant (induced u) := (baseSection K).induce_lc u h

theorem induced_field [Finite Q] (u : baseGroup K →* Q) (hu : IsLocallyConstant u) :
    ∃ (E : FieldPart) (_ : IsGalois ℚ E) (_ : NumberField E)
      (ρ : Gal(E/ℚ) →* Section.Wreath Gal(K/ℚ) Q),
      K ≤ E ∧ Function.Injective ρ ∧ (∀ g, ρ (restrict E g) = induced u g) ∧
      Nat.card Gal(E/ℚ) ≤ Nat.card Q ^ Nat.card Gal(K/ℚ) * Nat.card Gal(K/ℚ) := by
  obtain ⟨E,hE,he,ρ,hρ,hf⟩ := field_for (induced u) (induced_lc u hu)
  let : NumberField E := NumberField.of_module_finite ℚ E
  refine ⟨E,hE,inferInstance,ρ,?_,hρ,hf,?_⟩
  · intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,mem_fixedField_iff]
    intro g hg
    have h1 : restrict E g = 1 := MonoidHom.mem_ker.mp (by rw [restrict,E.restrictNormalHom_ker]; exact hg)
    have ht : induced u g = 1 := (hf g).symm.trans (by rw [h1,map_one])
    exact (K.mem_fixingSubgroup_iff _).mp (((baseSection K).induce_ker _ _).mp ht).1 x hx
  · apply (Nat.card_le_card_of_injective ρ hρ).trans
    rw [SemidirectProduct.card,Nat.card_fun]

variable [Algebra K E] (hj : ∀ a : K, (algebraMap K E a).val = a.val)

include hj in
theorem fixing_restrict (g : Absolute) :
    restrict E g ∈ Relative.fixing K E ↔ g ∈ baseGroup K := by
  erw [Relative.over_iff (K := K) (E := E) (g := restrict E g)]
  rw [baseGroup,K.mem_fixingSubgroup_iff]
  have he (x : K) : (restrict E g (algebraMap K E x)).val = g x.val :=
    (AlgEquiv.restrictNormalHom_apply E g _).trans (congrArg g (hj x))
  constructor
  · intro h x hx
    exact (he ⟨x,hx⟩).symm.trans ((congrArg Subtype.val (h ⟨x,hx⟩)).trans (hj ⟨x,hx⟩))
  · intro h x
    exact Subtype.ext ((he x).trans ((h _ x.property).trans (hj x).symm))

noncomputable def relativeRestrict (hj : ∀ a : K, (algebraMap K E a).val = a.val) :
    baseGroup K →* Relative.fixing K E :=
  ((restrict E).comp (baseGroup K).subtype).codRestrict _ fun g =>
    (fixing_restrict hj g.val).mpr g.property

theorem relativeRestrict_lc : IsLocallyConstant (relativeRestrict hj) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [((lc_restrict E).comp_continuous
    (continuous_subtype_val (p := (· ∈ baseGroup K)))).eventually_eq g] with a ha
  exact Subtype.ext ha

theorem relativeRestrict_surj : Function.Surjective (relativeRestrict hj) := by
  rintro ⟨a,ha⟩
  obtain ⟨g,hg⟩ := (show Function.Surjective (restrict E) from
    AlgEquiv.restrictNormalHom_surjective Omega) a
  subst a
  exact ⟨⟨g,(fixing_restrict hj g).mp ha⟩,rfl⟩

theorem relative_descend (u : baseGroup K →* Q)
    (ρ : Gal(E/ℚ) →* Section.Wreath Gal(K/ℚ) Q)
    (hρ : ∀ g, ρ (restrict E g) = induced u g) :
    ∃ U : Relative.fixing K E →* Q, U.comp (relativeRestrict hj) = u := by
  have h : (relativeRestrict hj).ker ≤ u.ker := by
    intro g hg
    have he : restrict E g = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
    change u g = 1
    rw [← (baseSection K).induce_left u g]
    change (induced u g.val).left 1 = _
    rw [← hρ g,he,map_one]
    rfl
  obtain ⟨f,hf⟩ := (relativeRestrict_surj hj).hasRightInverse
  exact ⟨MonoidHom.liftOfRightInverse _ f hf ⟨u,h⟩,
    MonoidHom.liftOfRightInverse_comp _ f hf ⟨u,h⟩⟩

end PrimeLift

/- # Lifting decomposition and inertia for all conjugate residue maps -/

namespace PrimeLift
open NumberField IntermediateField CrossedMatrices
variable {E : FieldPart} [IsGalois ℚ E] [NumberField E] {q : Nat.Primes}
    {v : Place E} {f : 𝓞 E →+* Residue q} {t : Absolute}

theorem place_data {d : ℕ} (h : Large v d) :
    ∃ (q : Nat.Primes) (f : 𝓞 E →+* Residue q) (t : Absolute),
      d < q.val ∧ RingHom.ker f = v.asIdeal ∧
      ∀ x, at_field E q (restrict E t • x) = f x := by
  obtain ⟨q,f,hf⟩ := place_residue v
  obtain ⟨s,hs⟩ := residue_conjugate E q f
  obtain ⟨t,ht⟩ := (show Function.Surjective (restrict E) from
    AlgEquiv.restrictNormalHom_surjective Omega) s
  refine ⟨q,f,t,?_,hf,by rw [ht]; exact hs⟩
  apply lt_of_not_ge
  intro hd
  apply h q.val q.property.pos hd
  rw [← hf,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero _ q.val]

omit [NumberField E] in
theorem conjugate_residue (hs : ∀ x, at_field E q (restrict E t • x) = f x)
    (g : Gal(E/ℚ)) (x : 𝓞 E) :
    at_field E q ((restrict E t * g * (restrict E t)⁻¹) • x) =
      f (g • ((restrict E t)⁻¹ • x)) ∧ f ((restrict E t)⁻¹ • x) = at_field E q x := by
  rw [mul_smul,mul_smul,hs,← hs ((restrict E t)⁻¹ • x),smul_inv_smul]
  exact ⟨rfl,rfl⟩

theorem lifted_inertia (hf : RingHom.ker f = v.asIdeal)
    (hs : ∀ x, at_field E q (restrict E t • x) = f x)
    (g : Gal(E/ℚ)) (hg : inertial v g) :
    ∃ a : Absolute, Inert q a ∧ restrict E (t⁻¹*a*t) = g := by
  have hx (x : 𝓞 E) :
      at_field E q ((restrict E t * g * (restrict E t)⁻¹) • x) = at_field E q x := by
    obtain ⟨h1,h2⟩ := conjugate_residue hs g x
    exact h1.trans (((inertial_iff hf g).mp hg _).trans h2)
  obtain ⟨a,ha,he⟩ := lift_inertia E q _ hx
  exact ⟨a,ha,by rw [map_mul,map_mul,map_inv,he]; group⟩

theorem lifted_decomp (hf : RingHom.ker f = v.asIdeal)
    (hs : ∀ x, at_field E q (restrict E t • x) = f x)
    (g : Gal(E/ℚ)) (hg : pull v g = v) :
    ∃ (a : Absolute) (n : ℕ), Inert q a ∧ restrict E (t⁻¹*(a*sigma q^n)*t) = g := by
  have hx (x : 𝓞 E) (h : at_field E q x = 0) :
      at_field E q ((restrict E t * g * (restrict E t)⁻¹) • x) = 0 := by
    obtain ⟨h1,h2⟩ := conjugate_residue hs g x
    rw [h1,← RingHom.mem_ker,hf]
    erw [← pull_mem,hg,← hf,RingHom.mem_ker,h2,h]
  obtain ⟨a,n,ha,he⟩ := PrimeLift.decomposition E q _ hx
  exact ⟨a,n,ha,by rw [map_mul,map_mul,map_inv,he]; group⟩

end PrimeLift

/- # Cyclic decomposition control descends to the induced field -/

namespace PrimeLift
open NumberField IntermediateField CrossedMatrices

variable {K E : FieldPart} [IsGalois ℚ K] [NumberField K]
    {Q : Type} [Group Q]

def Off (K : FieldPart) (q : Nat.Primes) : Prop := ∀ a, Inert q a → a ∈ baseGroup K

def CyclicSafe (u : baseGroup K →* Q) (q : Nat.Primes) : Prop :=
  Off K q ∧ ((∀ a, Inert q a → induced u a = 1) ∨
    ∀ t : Absolute, ∃ x : Q, ∀ g : baseGroup K, ∀ (a : Absolute) (n : ℕ),
      Inert q a → g.val = t⁻¹*(a*sigma q^n)*t → u g ∈ Subgroup.zpowers x)

variable [IsGalois ℚ E] [NumberField E] [Algebra K E]
    (hj : ∀ a : K, (algebraMap K E a).val = a.val)

theorem relative_good (u : baseGroup K →* Q)
    (ρ : Gal(E/ℚ) →* Section.Wreath Gal(K/ℚ) Q)
    (hρ : Function.Injective ρ) (he : ∀ g, ρ (restrict E g) = induced u g)
    (U : Relative.fixing K E →* Q) (hU : U.comp (relativeRestrict hj) = u)
    {d : ℕ} (h : ∀ q : Nat.Primes, d < q.val → CyclicSafe u q) :
    Relative.Good U d := by
  intro v hv hr
  obtain ⟨q,f,t,hq,hf,ht⟩ := place_data hv
  obtain ⟨h1,h2⟩ := h q hq
  constructor
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := lifted_inertia hf ht g hg
    apply (fixing_restrict hj _).mpr
    apply ((baseSection K).ker _).mpr
    rw [map_mul,map_mul,map_inv,((baseSection K).ker a).mp (h1 _ ha),mul_one,inv_mul_cancel]
  · rcases h2 with h2|h2
    · exfalso
      apply hr
      intro g hg
      obtain ⟨a,ha,rfl⟩ := lifted_inertia hf ht g hg
      apply hρ
      erw [he,map_one ρ,map_mul,map_mul,map_inv,h2 a ha,mul_one,inv_mul_cancel]
    · obtain ⟨x,hx⟩ := h2 t
      refine ⟨x,fun g => ?_⟩
      obtain ⟨a,n,ha,ha'⟩ := lifted_decomp hf ht g.val.val g.property
      let b := t⁻¹*(a*sigma q^n)*t
      have hb : b ∈ baseGroup K := (fixing_restrict hj b).mp
        (by change restrict E (t⁻¹*(a*sigma q^n)*t) ∈ _; rw [ha']; exact g.val.property)
      have hb' : relativeRestrict hj ⟨b,hb⟩ = g.val := Subtype.ext ha'
      rw [← hb',← MonoidHom.comp_apply,hU]
      exact hx _ a n ha rfl

namespace Layer

variable {P : Type} [Group P] [Finite P] [Finite Q] [IsTotallyComplex K]
    {p m : ℕ} [Fact p.Prime] [NeZero m] [HasEnoughRootsOfUnity K m]
    {z : K} (L : Layer p P Q)

theorem relative_palette (hz : IsPrimitiveRoot z p) (hm : ∀ x : P, x ^ m = 1) (d : ℕ) :
    ∃ B : Set (Defect p (baseGroup K)), B.Finite ∧ ∀ u : baseGroup K →* Q, IsLocallyConstant u →
      (∀ q : Nat.Primes, d < q.val → CyclicSafe u q) → L.relClass u ∈ B := by
  let b := Nat.card Q ^ Nat.card Gal(K/ℚ) * Nat.card Gal(K/ℚ)
  refine ⟨L.relativeCandidates hz (b+d),L.relativeCandidates_finite hz _,fun u hu h => ?_⟩
  obtain ⟨F,hF,hf,ρ,i,hρ,he,hd⟩ := induced_field u hu
  let : Algebra K F := (inclusion i).toRingHom.toAlgebra
  let : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun x => ((inclusion i).commutes x).symm
  have hj' (a : K) : (algebraMap K F a).val = a.val := rfl
  obtain ⟨U,hU⟩ := relative_descend hj' u ρ he
  have hg : Relative.Good U (b+d) := relative_good hj' u ρ hρ he U hU
    (fun q hq => h q (lt_of_le_of_lt (Nat.le_add_left d b) hq))
  rw [← hU]
  let : @IsGalois ℚ _ F _ DivisionRing.toRatAlgebra := hF
  let : @IsScalarTower ℚ K F _ _ (DivisionRing.toRatAlgebra (R := F)).toSMul := by
    exact IsScalarTower.of_algebraMap_eq (fun x => ((inclusion i).commutes x).symm)
  exact L.relative_model (algebraMap F Omega) hj' (relativeRestrict hj')
    (relativeRestrict_lc hj') (fun g x => AlgEquiv.restrictNormalHom_apply F g.val x)
    hz hm U (hd.trans (Nat.le_add_right _ _)) hg

end Layer

end PrimeLift

namespace PrimeLift
open NumberField IntermediateField InverseGalois

instance galois_rat (K : FieldPart) [IsGalois ℚ K] :
    @IsGalois ℚ _ K _ DivisionRing.toRatAlgebra := inferInstanceAs (IsGalois ℚ K)

theorem base_iff (K : FieldPart) [IsGalois ℚ K] (g : Absolute) :
    g ∈ baseGroup K ↔ restrict K g = 1 := by
  rw [← MonoidHom.mem_ker,restrict,K.restrictNormalHom_ker]

variable {Q : Type} [Group Q]

theorem enough_ground (m : ℕ) (hm : 2 < m) (u : Absolute →* Q) (hu : IsLocallyConstant u) :
    ∃ (E : FieldPart) (_ : NumberField E) (_ : IsGalois ℚ E) (_ : IsTotallyComplex E)
      (_ : HasEnoughRootsOfUnity E m) (ρ : Gal(E/ℚ) →* Q), ∀ g, ρ (restrict E g) = u g := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Omega m
  let K := ℚ⟮z⟯
  let : IsCyclotomicExtension {m} ℚ K := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : NumberField K := NumberField.of_module_finite ℚ K
  let f := u.prod (restrict K)
  have hf : IsLocallyConstant f := hu.comp₂ (lc_restrict K) Prod.mk
  obtain ⟨E,hE,he,ρ,_,hρ⟩ := field_for f hf
  let : NumberField E := NumberField.of_module_finite ℚ E
  have hk : K ≤ E := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,mem_fixedField_iff]
    intro g hg
    have h1 : restrict E g = 1 := (base_iff E g).mp hg
    have ht : restrict K g = 1 := (congrArg Prod.snd (hρ g)).symm.trans (by rw [h1,map_one]; rfl)
    exact (K.mem_fixingSubgroup_iff _).mp ((base_iff K g).mpr ht) x hx
  have hz' : IsPrimitiveRoot (⟨z,hk (mem_adjoin_simple_self _ _)⟩ : E) m :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  let : IsTotallyComplex E := nrRealPlaces_eq_zero_iff.mp (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hm hz')
  refine ⟨E,inferInstance,hE,inferInstance,⟨⟨_,hz'⟩,inferInstance⟩,
    (MonoidHom.fst _ _).comp ρ,fun g => congrArg Prod.fst (hρ g)⟩

theorem absolute_quotient {G : Type*} [Group G] [Finite G] (h : IsRealizable ℚ G) :
    ∃ f : Absolute →* G, IsLocallyConstant f ∧ Function.Surjective f := by
  obtain ⟨⟨K,_,_,_,e⟩⟩ := h.exists_realization
  let : Finite Gal(K/ℚ) := Finite.of_equiv G e.toEquiv
  let : FiniteDimensional ℚ K := IsGalois.finiteDimensional_of_finite ℚ K
  let j : K →ₐ[ℚ] Omega := IsAlgClosed.lift
  let : Algebra K Omega := j.toRingHom.toAlgebra
  let : IsScalarTower ℚ K Omega := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let r : Absolute →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  have he : r.ker = j.fieldRange.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker,j.fieldRange.mem_fixingSubgroup_iff]
    have eq (x : K) : j (r g x) = g (j x) := g.restrictNormal_commutes K x
    constructor
    · rintro hh x ⟨y,rfl⟩
      exact (eq y).symm.trans (by rw [hh]; rfl)
    · intro hh
      exact AlgEquiv.ext (fun x => j.injective ((eq x).trans (hh _ ⟨x,rfl⟩)))
  let : FiniteDimensional ℚ j.fieldRange :=
    Module.Finite.of_surjective j.equivFieldRange.toLinearMap j.equivFieldRange.surjective
  have hr : IsLocallyConstant r := lc_hom_of_open_ker r (by
    rw [he]
    exact j.fieldRange.fixingSubgroup_isOpen)
  exact ⟨e.symm.toMonoidHom.comp r,hr.comp e.symm,
    e.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective Omega)⟩

end PrimeLift

/- # Bounded pullbacks of central factor sets -/

namespace ArithmeticInput
open NumberField IntermediateField
def Bounded (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [IsGalois ℚ K]
    (p m : ℕ) : Prop :=
  let Ω := AlgebraicClosure ℚ
  let Γ := Gal(Ω/ℚ)
  let N := K.fixingSubgroup
  letI : ∀ q : Nat.Primes, Fact q.val.Prime := fun q => ⟨q.property⟩
  ∀ h : ∀ q : Nat.Primes, Nonempty (𝓞 Ω →+* AlgebraicClosure (ZMod q.val)),
  let v := fun q => (h q).some
  ∀ l : ∀ q : Nat.Primes, ∃ t : Γ, ∀ a : 𝓞 Ω, v q (t • a) = v q a ^ q.val,
  let σ := fun q => (l q).choose
  let I (q : Nat.Primes) (t : Γ) := ∀ a : 𝓞 Ω, v q (t • a) = v q a
  ∀ (R Q : Type) [Group R] [Group Q] [Finite R] [Finite Q] (π : R →* Q) (z : R → ZMod p),
  (∀ x : R, x^m = 1) → Function.Surjective π → z 1 = 0 →
  (∀ x y, π x = 1 → π y = 1 → z (x*y) = z x + z y) →
  (∀ x y, π x = 1 → π y = 1 → z x = z y → x = y) →
  (∀ x y, π x = 1 → x*y = y*x) →
  ∀ d : ℕ, ∃ S : Set (N × N → ZMod p), S.Finite ∧
  ∀ u : N →* Q, IsLocallyConstant u →
  (∀ q : Nat.Primes, d < q.val → (∀ a, I q a → a ∈ N) ∧
    ((∀ t : Γ, ∀ g : N, I q (t*g.val*t⁻¹) → u g = 1) ∨
      ∀ t : Γ, ∃ x : Q, ∀ (g : N) (a : Γ) (n : ℕ),
        I q a → g.val = t⁻¹*(a*σ q^n)*t → u g ∈ Subgroup.zpowers x)) →
  ∀ f : N → R, IsLocallyConstant f → (∀ a, π (f a) = u a) →
    ∃ c ∈ S, ∃ b : N → ZMod p, IsLocallyConstant b ∧
      ∀ x y, z (f x * f y * (f (x*y))⁻¹) - c (x,y) = b x + b y - b (x*y)

end ArithmeticInput

/- # Producing bases with the finite factor set property -/

namespace PrimeLift
open NumberField IntermediateField InverseGalois

set_option maxHeartbeats 800000 in
theorem bounded_input (K : FieldPart) [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (p m : ℕ) [Fact p.Prime] [NeZero m] [HasEnoughRootsOfUnity K p] [HasEnoughRootsOfUnity K m] :
    ArithmeticInput.Bounded K p m := by
  classical
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  unfold ArithmeticInput.Bounded
  dsimp only
  intro _ _ R Q _ _ _ _ π z hm ho hz ha hi hc d
  let D : Layer p R Q := ⟨π,ho,z,hz,ha,hi,hc⟩
  obtain ⟨S,hS,hs⟩ := D.relative_palette hζ hm d
  let φ := QuotientAddGroup.mk' (boundaries p (baseGroup K))
  choose a he using (show ∀ x : Defect p (baseGroup K), ∃ c, φ c = x from
    fun x => QuotientAddGroup.mk_surjective x)
  refine ⟨a '' S,hS.image a,fun u hu h f hf hl => ?_⟩
  have hg (q : Nat.Primes) (hq : d < q.val) : CyclicSafe u q := by
    obtain ⟨h0,h1⟩ := h q hq
    refine ⟨h0,h1.imp (fun hh b hb => ?_) (fun h => h)⟩
    refine ((baseSection K).induce_ker _ _).mpr ⟨h0 b hb,fun i => ?_⟩
    apply hh ((baseSection K).t i)
    let x : baseGroup K := ⟨b,h0 b hb⟩
    have he : ((baseSection K).t i) * ((baseSection K).delta b i).val *
        ((baseSection K).t i)⁻¹ = b := by
      rw [show ((baseSection K).delta b i).val = _ from (baseSection K).delta_mem x i]
      change _ * (_⁻¹ * b * _) * _ = _
      group
    rw [he]
    exact hb
  refine ⟨_,⟨_,hs u hu hg,rfl⟩,?_⟩
  have eq : φ ((fun ab => z (err f ab.1 ab.2)) - a (D.relClass u)) = 0 := by
    rw [map_sub,he,sub_eq_zero]
    exact D.obstruction_same hf (hu.comp D.sec) u hl (fun a => D.sec_spec _)
  exact (QuotientAddGroup.eq_zero_iff _).mp eq

theorem ground_input (Q : Type) [Group Q] [Finite Q] (hQ : IsRealizable ℚ Q)
    (p m : ℕ) [Fact p.Prime] [NeZero m] :
    ∃ (K : FieldPart) (_ : NumberField K) (_ : IsGalois ℚ K) (_ : IsTotallyComplex K)
      (_ : HasEnoughRootsOfUnity K p) (_ : HasEnoughRootsOfUnity K m) (ρ : Gal(K/ℚ) →* Q),
      Function.Surjective ρ ∧ ArithmeticInput.Bounded K p m := by
  obtain ⟨u,hu,ho⟩ := absolute_quotient hQ
  let n := 4*p*m
  have hn : 2 < n := by
    have h : 4 ≤ 4*p := Nat.le_mul_of_pos_right _ (NeZero.pos p)
    exact lt_of_lt_of_le (by omega : 2 < 4*p) (Nat.le_mul_of_pos_right _ (NeZero.pos m))
  let : NeZero n := ⟨by omega⟩
  obtain ⟨K,hK,hG,hC,hR,ρ,hρ⟩ := enough_ground n hn u hu
  let : HasEnoughRootsOfUnity K p := HasEnoughRootsOfUnity.of_dvd K
    (dvd_mul_of_dvd_left (dvd_mul_left p 4) m : p ∣ n)
  let : HasEnoughRootsOfUnity K m := HasEnoughRootsOfUnity.of_dvd K (dvd_mul_left m (4*p) : m ∣ n)
  refine ⟨K,hK,hG,hC,inferInstance,inferInstance,ρ,?_,bounded_input K p m⟩
  intro q
  obtain ⟨g,rfl⟩ := ho q
  exact ⟨_,hρ g⟩

end PrimeLift

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H1_R1.H1 := PrimeLift.ground_input
