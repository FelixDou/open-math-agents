import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H1_R1

-- Credit: @FelixDou

/- Use the inclusion algebra on subfields of a fixed algebraic closure. -/
local instance (priority := 2000) igFldAlgebra {R' K L : Type*}
    [Field K] [Field L] [Algebra K L] (S : IntermediateField K L)
    [CommSemiring R'] [SMul R' K] [Algebra R' L] [IsScalarTower R' K L] : Algebra R' S :=
  S.algebra'

namespace GaloisLift

theorem pow_mod_period {N: Type} [Group N] {p: ℕ} {x: N} (hp: x ^ p = 1) (n: ℕ) :
    x ^ (n % p) = x ^ n:=by
  rw [← pow_mod_orderOf,Nat.mod_mod_of_dvd n (orderOf_dvd_of_pow_eq_one hp),
    pow_mod_orderOf]

theorem valpow_add {N: Type} [Group N] {p: ℕ} [NeZero p] {x: N} (hp: x ^ p = 1)
    (a b: ZMod p): x ^ (a+b).val = x ^ a.val * x ^ b.val:=by
  rw [ZMod.val_add,pow_mod_period hp,pow_add]

end GaloisLift

/- # Finite Ramsey theorem for simultaneous subset colorings -/

namespace PrimeLift
open Finset

def Ramsey (C: Type) (k: ℕ): Prop:=
  ∀ m,∃ n: ℕ,∀ {I: Type} (s: Finset I),n ≤ s.card → ∀ f: Finset I → C,
    ∃ t ⊆ s,t.card = m ∧ ∃ c: C,∀ a ⊆ t,a.card = k → f a = c

variable {C: Type} {k: ℕ}

theorem Ramsey.focus (h: Ramsey C k) (m: ℕ) :
    ∃ n: ℕ,∀ {I: Type} (s: Finset I),n ≤ s.card → ∀ f: Finset I → C,
      ∃ t ⊆ s,t.card = m ∧ ∃ g: I → C,∀ a ⊆ t,a.card = k+1 → ∃ i ∈ a,f a = g i:=by
  classical
  induction m with
  | zero =>
    refine ⟨0,fun {_} s _ f => ⟨∅,empty_subset _,rfl,fun _ => f ∅,?_⟩⟩
    intro a ha hc
    rw [subset_empty.mp ha,card_empty] at hc
    omega
  | succ m ih =>
    obtain ⟨r,hr⟩:=ih
    obtain ⟨n,hn⟩:=h r
    refine ⟨n+1,?_⟩
    intro I s hs f
    obtain ⟨x,hx⟩:=card_pos.mp (show 0 < s.card by omega)
    obtain ⟨u,hu,he,c,hc⟩:=hn (s.erase x) (by rw [card_erase_of_mem hx]; omega)
      (fun a => f (insert x a))
    obtain ⟨v,hv,hm,g,hg⟩:=hr u he.ge f
    have hnv: x ∉ v:=fun h => notMem_erase x s (hu (hv h))
    refine ⟨insert x v,insert_subset hx (hv.trans (hu.trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hnv,hm],fun i => if i = x then c else g i,?_⟩
    intro a ha hcard
    by_cases hxa: x ∈ a
    · refine ⟨x,hxa,?_⟩
      have he' : a.erase x ⊆ v:=by simpa [hnv] using erase_subset_erase x ha
      dsimp only; rw [if_pos rfl,← hc _ (he'.trans hv) (by rw [card_erase_of_mem hxa,hcard]; omega)]
      rw [insert_erase hxa]
    · obtain ⟨i,hi,he'⟩:=hg a ((subset_insert_iff_of_notMem hxa).mp ha) hcard
      exact ⟨i,hi,by dsimp only; rw [if_neg (show i ≠ x from fun eq => hxa (eq ▸ hi)),he']⟩

theorem ramsey (C: Type) [Finite C] (k: ℕ): Ramsey C k:=by
  classical
  let: Fintype C:=Fintype.ofFinite C
  induction k with
  | zero =>
    intro m
    refine ⟨m,?_⟩
    intro I s h f
    obtain ⟨a,ha,he⟩:=exists_subset_card_eq h
    exact ⟨a,ha,he,f ∅,fun b _ hb => congrArg f (card_eq_zero.mp hb)⟩
  | succ k ih =>
    intro m
    obtain ⟨n,hn⟩:=ih.focus (Fintype.card C * m)
    refine ⟨n,?_⟩
    intro I s hs f
    obtain ⟨t,ht,he,g,hg⟩:=hn s hs f
    have hm: (univ: Finset C).card * m ≤ t.card:=by rw [card_univ,he]
    obtain ⟨c,_,hc⟩:=exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f:=g) (fun _ _ => mem_univ _) ⟨f ∅,mem_univ _⟩ hm
    obtain ⟨u,hu,he'⟩:=exists_subset_card_eq hc
    have hu' : u ⊆ t:=hu.trans (filter_subset _ _)
    refine ⟨u,hu'.trans ht,he',c,?_⟩
    intro a ha hc'
    obtain ⟨i,hi,h⟩:=hg a (ha.trans hu') hc'
    exact h.trans (mem_filter.mp (hu (ha hi))).2

theorem simultaneous (C: Type) [Finite C] (k m: ℕ) :
    ∃ n: ℕ,∀ {I: Type} (s: Finset I),n ≤ s.card → ∀ f: Finset I → C,
      ∃ t ⊆ s,t.card = m ∧
        ∀ a ⊆ t,∀ b ⊆ t,a.card = b.card → a.card ≤ k → f a = f b:=by
  induction k generalizing m with
  | zero =>
    refine ⟨m,?_⟩
    intro I s h f
    obtain ⟨a,ha,he⟩:=exists_subset_card_eq h
    refine ⟨a,ha,he,?_⟩
    intro b _ c _ hbc hb
    rw [card_eq_zero.mp (by omega: b.card = 0),card_eq_zero.mp (by omega: c.card = 0)]
  | succ k ih =>
    obtain ⟨r,hr⟩:=ih m
    obtain ⟨n,hn⟩:=ramsey C (k+1) r
    refine ⟨n,?_⟩
    intro I s hs f
    obtain ⟨u,hu,he,c,hc⟩:=hn s hs f
    obtain ⟨t,ht,hm,hf⟩:=hr u he.ge f
    refine ⟨t,ht.trans hu,hm,?_⟩
    intro a ha b hb h hle
    by_cases hk: a.card ≤ k
    · exact hf a ha b hb h hk
    · exact (hc a (ha.trans ht) (by omega)).trans (hc b (hb.trans ht) (by omega)).symm

end PrimeLift

/- # Bounded degree on Boolean choices -/

namespace PrimeLift
open Finset

variable {I R M: Type} [DecidableEq I]

/-- Finite sums of functions supported on supersets of at most k points. -/
inductive Low [AddCommMonoid R] (k: ℕ): (Finset I → R) → Prop
  | term (t: Finset I) (h: t.card ≤ k) (r: R) :
      Low k (fun s => if t ⊆ s then r else 0)
  | add {f g: Finset I → R}: Low k f → Low k g → Low k (fun s => f s + g s)

namespace Low

variable {k l: ℕ}

section Additive
variable [AddCommMonoid R] {f g: Finset I → R}

theorem const (k: ℕ) (x: R): Low k (fun _: Finset I => x):=by
  simpa using term (k:=k) (∅ : Finset I) (by simp) x

theorem mono (h: Low k f) (hk: k ≤ l): Low l f:=by
  induction h with
  | term t ht r => exact term t (ht.trans hk) r
  | add _ _ a b => exact add a b

theorem sum {J: Type} {s: Finset J} {u: J → Finset I → R}
    (h: ∀ j ∈ s,Low k (u j)): Low k (fun a => ∑ j ∈ s,u j a):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (I:=I) k (0: R)
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact add (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem map [AddCommMonoid M] (h: Low k f) (u: R →+ M) :
    Low k (fun s => u (f s)):=by
  induction h with
  | term t ht r => simpa only [apply_ite u,map_zero] using term t ht (u r)
  | add _ _ a b => simp only [map_add]; exact add a b

end Additive

section Ring
variable [Ring R] {f g: Finset I → R}

theorem mul (hf: Low k f) (hg: Low l g): Low (k+l) (fun s => f s * g s):=by
  induction hf with
  | term t ht r =>
    induction hg with
    | term u hu a =>
      have htu: (t ∪ u).card ≤ k+l:=(card_union_le _ _).trans (Nat.add_le_add ht hu)
      convert term (t ∪ u) htu (r*a) using 1
      ext s
      by_cases h: t ⊆ s <;> by_cases h' : u ⊆ s <;> simp [union_subset_iff,h,h']
    | add _ _ a b => simp only [mul_add]; exact add a b
  | add _ _ a b => simp only [add_mul]; exact add a b

theorem pow (hf: Low k f) (n: ℕ): Low (n*k) (fun s => f s ^ n):=by
  induction n with
  | zero => simpa using const (I:=I) 0 (1: R)
  | succ n h =>
    simp only [pow_succ,Nat.succ_mul]
    exact h.mul hf

theorem sub (hf: Low k f) (hg: Low k g): Low k (fun s => f s - g s):=by
  simp only [sub_eq_add_neg]
  exact add hf (hg.map (AddMonoidHom.mk' (fun x: R => -x) (fun _ _ => neg_add ..)))

theorem switch (i: I) (a b: R) :
    Low 1 (fun s: Finset I => if i ∈ s then a else b):=by
  convert add (term {i} (by simp) (a-b)) (const (I:=I) 1 b) using 1
  ext s
  simp only [singleton_subset_iff]
  split <;> simp

end Ring

end Low
end PrimeLift

/- # The alternating difference on a prime power of variables -/

namespace PrimeLift
open Finset

variable {I V: Type} [AddCommGroup V]

def diff (f: Finset I → V) (s: Finset I): V:=
  ∑ t ∈ s.powerset,(-1:ℤ)^t.card • f t

theorem diff_const (x: V) {s: Finset I} (hs: s.Nonempty) :
    diff (fun _ => x) s = 0:=by
  rw [diff,← Finset.sum_smul,sum_powerset_neg_one_pow_card_of_nonempty hs,zero_smul]

theorem diff_sub (f g: Finset I → V) (s: Finset I) :
    diff (fun a => f a - g a) s = diff f s - diff g s:=by
  simp only [diff,smul_sub,sum_sub_distrib]

theorem diff_apply {J: Type} (f: Finset I → J → V) (s: Finset I) (j: J) :
    diff f s j = diff (fun a => f a j) s:=by
  simp only [diff,Finset.sum_apply,Pi.smul_apply]

theorem Low.diff_eq_zero [DecidableEq I] {k: ℕ} {f: Finset I → V}
    (h: Low k f) {s: Finset I} (hs: k < s.card): diff f s = 0:=by
  induction h with
  | add h g a b =>
    simp only [diff,smul_add,sum_add_distrib] at *
    rw [a,b,add_zero]
  | term t ht v =>
    obtain ⟨i,hi,hn⟩:=exists_mem_notMem_of_card_lt_card (ht.trans_lt hs)
    unfold diff
    rw [← insert_erase hi]
    rw [sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
    apply Finset.sum_eq_zero
    intro u hu
    have hni:=notMem_mono (mem_powerset.mp hu) (notMem_erase i s)
    simp [card_insert_of_notMem hni,subset_insert_iff_of_notMem hn,pow_succ]
    split <;> simp

theorem prime_power_difference {p n: ℕ} (hp: p.Prime)
    (hv: ∀ x: V,p • x = 0) {s: Finset I} (hs: s.card = p^n)
    (f: Finset I → V)
    (h: ∀ a ⊆ s,∀ b ⊆ s,a.card = b.card → f a = f b)
    (hz: diff f s = 0): f s = f ∅ :=by
  classical
  let g (a: Finset I):=(-1:ℤ)^a.card • (f a - f s)
  have hpos: 0 < s.card:=hs.symm ▸ pow_pos hp.pos n
  have he: ∑ a ∈ s.powerset,g a = 0:=
    (diff_sub f (fun _ => f s) s).trans (by rw [hz,diff_const _ (card_pos.mp hpos),sub_zero])
  have ex (i: ℕ): ∃ v: V,∀ a ⊆ s,a.card = i → g a = v:=by
    by_cases hi: i ≤ s.card
    · obtain ⟨t,ht,he⟩:=exists_subset_card_eq hi
      exact ⟨g t,fun a ha ha' => by
        unfold g
        rw [ha',he,h a ha t ht (ha'.trans he.symm)]⟩
    · exact ⟨0,fun a ha he => (hi (he ▸ card_le_card ha)).elim⟩
  choose v hv' using ex
  have he' : ∑ i ∈ range (s.card+1),s.card.choose i • v i = 0:=by
    rw [← sum_powerset_apply_card]
    exact (sum_congr rfl fun a ha => (hv' a.card a (mem_powerset.mp ha) rfl).symm).trans he
  rw [sum_eq_single 0] at he'
  · rw [Nat.choose_zero_right,one_smul,← hv' 0 ∅ (empty_subset _) rfl] at he'
    simpa [g,sub_eq_zero,eq_comm] using he'
  · intro i _ hn
    by_cases hi: i = s.card
    · rw [hi,← hv' _ s (Subset.refl _) rfl]
      simp [g]
    · rw [hs]
      obtain ⟨a,ha⟩:=hp.dvd_choose_pow (n:=n) hn (hi ∘ (·.trans hs.symm))
      rw [ha,Nat.mul_comm,mul_smul,hv,smul_zero]
  · simp

end PrimeLift

/- # Finite differences of functions on a finite p-group -/

namespace PrimeLift
open RegularWreathProduct
open scoped commutatorElement

variable {P: Type} [Group P] {p: ℕ} [Fact p.Prime]

abbrev Table (p: ℕ) (P: Type) [Group P]:=Multiplicative (ZMod p) ≀ᵣ P

def row (f: P → ZMod p): Table p P:=⟨fun x => Multiplicative.ofAdd (f x),1⟩

theorem row_commutator (f: P → ZMod p) (a: P) :
    ⁅row f,inl a⁻¹⁆ = row (fun x => f x - f (a*x)):=by
  apply RegularWreathProduct.ext
  · funext x
    simp [commutatorElement_def,row,sub_eq_add_neg]
  · simp [commutatorElement_def,row]

theorem table_nilpotent [Finite P] (h: IsPGroup p P): Group.IsNilpotent (Table p P):=by
  obtain ⟨n,hn⟩:=IsPGroup.iff_card.mp h
  apply IsPGroup.isNilpotent (p:=p)
  apply IsPGroup.iff_card.mpr
  refine ⟨Nat.card P + n,?_⟩
  rw [RegularWreathProduct.card,pow_add]
  have hp: Nat.card (Multiplicative (ZMod p)) = p:=
    (Nat.card_congr Multiplicative.ofAdd.symm).trans (Nat.card_zmod p)
  rw [hp,hn]

theorem shift_depth {n: ℕ} {f: P → ZMod p}
    (h: row f ∈ (⊤ : Subgroup (Table p P)).lowerCentralSeries n) (a: P) :
    row (fun x => f x - f (a*x)) ∈ (⊤ : Subgroup (Table p P)).lowerCentralSeries (n+1):=by
  rw [← row_commutator,Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mem_commutator h (Subgroup.mem_top _)

end PrimeLift

/- # A uniform degree bound for words in finite p-groups -/

namespace PrimeLift

/-- The group of all word maps on the indicated alphabet. -/
def words (P I: Type) [Group P]: Subgroup ((I → P) → P):=
  Subgroup.closure (Set.range fun i: I => fun x: I → P => x i)

variable {I P: Type} [DecidableEq I] [Group P] {p: ℕ} [Fact p.Prime]

def toggle (x y: I → P) (s: Finset I) (i: I): P:=
  if i ∈ s then x i else y i

theorem prefix_degree {k: ℕ} {f: P → ZMod p} {w: Finset I → P} (i: I) (a b: P)
    (h: Low (k+1) (fun s => f (w s)))
    (hd: ∀ z,Low k (fun s => f (w s) - f (z * w s))) :
    Low (k+1) (fun s => f ((if i ∈ s then a else b) * w s)):=by
  have ha:=(hd a).mul (Low.switch i 1 0)
  have hb:=(hd b).mul (Low.switch i 0 1)
  convert h.sub (ha.add hb) using 1
  funext s
  by_cases hs: i ∈ s <;> simp [hs]

theorem word_degree_aux (x y: I → P) (k n: ℕ)
    (he: (⊤ : Subgroup (Table p P)).lowerCentralSeries (n+k) = ⊥)
    (f: P → ZMod p) (hf: row f ∈ (⊤ : Subgroup (Table p P)).lowerCentralSeries n)
    {w: (I → P) → P} (hw: w ∈ words P I) :
    Low k (fun s => f (w (toggle x y s))):=by
  induction k generalizing n f w with
  | zero =>
    rw [Nat.add_zero] at he
    rw [he,Subgroup.mem_bot] at hf
    have hz (a: P): f a = 0:=congrArg (fun z: Table p P => z.left a) hf
    simp only [hz]
    exact Low.const _ _
  | succ k ih =>
    have hd {u: (I → P) → P} (hu: u ∈ words P I) (a: P) :
        Low k (fun s => f (u (toggle x y s)) - f (a * u (toggle x y s))):=
      ih (n+1) (by rwa [show n+1+k = n+(k+1) by omega]) _ (shift_depth hf a) hu
    induction hw using Subgroup.closure_induction_left with
    | one => exact Low.const _ (f 1)
    | mul_left a ha u hu h =>
      obtain ⟨i,rfl⟩:=ha
      exact prefix_degree i (x i) (y i) h (hd hu)
    | inv_mul_cancel a ha u hu h =>
      obtain ⟨i,rfl⟩:=ha
      have ht (s: Finset I): (toggle x y s i)⁻¹ =
          if i ∈ s then (x i)⁻¹ else (y i)⁻¹:=by simp [toggle,apply_ite Inv.inv]
      simp only [Pi.mul_apply,Pi.inv_apply,ht]
      exact prefix_degree i (x i)⁻¹ (y i)⁻¹ h (hd hu)

theorem word_degree [Finite P] (hp: IsPGroup p P) :
    ∃ k: ℕ,∀ {J: Type} [DecidableEq J] (x y: J → P) (w: words P J)
      (f: P → ZMod p),Low k (fun s: Finset J => f (w.val (toggle x y s))):=by
  obtain ⟨k,hk⟩:=Subgroup.nilpotent_iff_lowerCentralSeries.mp (table_nilpotent hp)
  refine ⟨k,fun {_} _ x y w f => word_degree_aux x y k 0 (by rwa [Nat.zero_add])
    f (by simp) w.property⟩

end PrimeLift

/- # Evaluation,lifting and substitution of words -/

namespace PrimeLift
variable {P Q I J: Type} [Group P] [Group Q]

def letter (P: Type) [Group P] {I: Type} (i: I): words P I:=
  ⟨fun x => x i,Subgroup.subset_closure ⟨i,rfl⟩⟩

def value (x: I → P): words P I →* P:=
  (Pi.evalMonoidHom (fun _: I → P => P) x).comp (words P I).subtype

@[simp] theorem value_apply (x: I → P) (w: words P I): value x w = w.val x:=rfl

@[simp] theorem value_letter (x: I → P) (i): value x (letter P i) = x i:=rfl

theorem value_trivial (w: words P I): w.val 1 = 1:=by
  obtain ⟨w,hw⟩:=w
  dsimp only
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨_,rfl⟩:=hx; rfl
  | one => rfl
  | mul _ _ _ _ a b => exact (congrArg₂ (· * ·) a b).trans (one_mul _)
  | inv _ _ a => exact (congrArg Inv.inv a).trans inv_one

theorem lift_word (π: P →* Q) (w: words Q I) :
    ∃ v: words P I,∀ x,π (v.val x) = w.val (π ∘ x):=by
  obtain ⟨w,hw⟩:=w
  dsimp only
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩:=hx; exact ⟨letter P i,fun _ => rfl⟩
  | one => exact ⟨1,fun _ => map_one π⟩
  | mul _ _ _ _ a b =>
    obtain ⟨g,hg⟩:=a
    obtain ⟨h,hh⟩:=b
    exact ⟨g*h,fun x => (map_mul π (g.val x) (h.val x)).trans (congrArg₂ (· * ·) (hg x) (hh x))⟩
  | inv _ _ a =>
    obtain ⟨g,hg⟩:=a
    exact ⟨g⁻¹,fun x => (map_inv π (g.val x)).trans (congrArg Inv.inv (hg x))⟩

end PrimeLift

/- # Scalar lifting defects modulo locally constant coboundaries -/

namespace PrimeLift

variable {Γ P I X: Type} [Group Γ] [TopologicalSpace Γ] [Group P] {p: ℕ}

theorem locally_constant_pi {T: Type} [TopologicalSpace T] [Finite I]
    {f: T → I → X} (hf: ∀ i,IsLocallyConstant fun t => f t i): IsLocallyConstant f:=by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  exact (Filter.eventually_all.mpr (fun i => (hf i).eventually_eq t)).mono fun _ h => funext h

def boundaries (p: ℕ) (Γ: Type) [Group Γ] [TopologicalSpace Γ] :
    AddSubgroup (Γ × Γ → ZMod p) where
  carrier:={c | ∃ u: Γ → ZMod p,IsLocallyConstant u ∧
    ∀ a b,c (a,b) = u a + u b - u (a*b)}
  zero_mem' :=⟨fun _ => 0,IsLocallyConstant.const _,fun _ _ => by simp⟩
  add_mem' :=by
    rintro c d ⟨u,hu,h⟩ ⟨v,hv,k⟩
    refine ⟨fun a => u a + v a,hu.comp₂ hv (· + ·),?_⟩
    intro a b
    rw [Pi.add_apply,h,k]
    dsimp only; ring
  neg_mem' :=by
    rintro c ⟨u,hu,h⟩
    refine ⟨fun a => -u a,hu.comp Neg.neg,?_⟩
    intro a b
    rw [Pi.neg_apply,h]
    dsimp only; ring

abbrev Defect (p: ℕ) (Γ: Type) [Group Γ] [TopologicalSpace Γ]:=
  (Γ × Γ → ZMod p) ⧸ boundaries p Γ

theorem killed (x: Defect p Γ): p • x = 0:=by
  obtain ⟨f,rfl⟩:=QuotientAddGroup.mk_surjective x
  change p • QuotientAddGroup.mk' (boundaries p Γ) f = _
  rw [← map_nsmul]
  have hf: p • f = 0:=by ext; simp [nsmul_eq_mul]
  rw [hf,map_zero]

def err (f: Γ → P) (a b: Γ): P:=f a * f b * (f (a*b))⁻¹

def obstruction (z: P → ZMod p) (f: Γ → P): Defect p Γ:=
  QuotientAddGroup.mk' (boundaries p Γ) fun ab => z (err f ab.1 ab.2)

theorem obstruction_zero (z: P → ZMod p) (f: Γ → P) :
    obstruction z f = 0 ↔ ∃ u: Γ → ZMod p,IsLocallyConstant u ∧
      ∀ a b,z (err f a b) = u a + u b - u (a*b):=
  QuotientAddGroup.eq_zero_iff _

theorem obstruction_trivial {z: P → ZMod p} (hz: z 1 = 0) :
    obstruction z (fun _: Γ => 1) = 0:=by
  apply (obstruction_zero _ _).mpr
  exact ⟨_,IsLocallyConstant.const 0,fun a b => by simp [err,hz,Function.const]⟩

end PrimeLift

/- # A coordinate on a central kernel of prime order -/

namespace PrimeLift

structure Layer (p: ℕ) (P Q: Type) [Group P] [Group Q] where
  π: P →* Q
  onto: Function.Surjective π
  z: P → ZMod p
  zero: z 1 = 0
  add: ∀ a b,π a = 1 → π b = 1 → z (a*b) = z a + z b
  inj: ∀ a b,π a = 1 → π b = 1 → z a = z b → a = b
  central: ∀ a b,π a = 1 → a * b = b * a

namespace Layer
variable {p: ℕ} {P Q J: Type} [Group P] [Group Q] (D: Layer p P Q)

def kernel (J: Type): Subgroup (words P J) where
  carrier:={w | ∀ x,D.π (w.val x) = 1}
  one_mem' :=fun _ => map_one D.π
  mul_mem' :=by
    intro a b ha hb x
    exact (map_mul D.π (a.val x) (b.val x)).trans
      ((congrArg₂ (· * ·) (ha x) (hb x)).trans (one_mul _))
  inv_mem' :=by
    intro a ha x
    exact (map_inv D.π (a.val x)).trans ((congrArg Inv.inv (ha x)).trans inv_one)

theorem commute {w: words P J} (h: w ∈ D.kernel J) (u: words P J) :
    w * u = u * w:=
  Subtype.ext (funext fun x => D.central _ _ (h x))

theorem exponent {w: words P J} (h: w ∈ D.kernel J): w ^ p = 1:=by
  have e (a: P) (ha: D.π a = 1) (n: ℕ): D.z (a^n) = n • D.z a:=by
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

def code (w: words P J): (J → P) → ZMod p:=fun x => D.z (w.val x)

theorem code_inj {u v: words P J} (hu: u ∈ D.kernel J) (hv: v ∈ D.kernel J)
    (e: D.code u = D.code v): u = v:=
  Subtype.ext (funext fun x => D.inj _ _ (hu x) (hv x) (congrFun e x))

theorem code_mul {u v: words P J} (hu: u ∈ D.kernel J) (hv: v ∈ D.kernel J) :
    D.code (u*v) = D.code u + D.code v:=
  funext fun x => D.add _ _ (hu x) (hv x)

theorem code_pow {w: words P J} (h: w ∈ D.kernel J) (n: ℕ) :
    D.code (w^n) = n • D.code w:=by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    exact funext fun _ => D.zero
  | succ n ih =>
    rw [pow_succ,D.code_mul ((D.kernel J).pow_mem h _) h,ih,add_nsmul,one_smul]

variable [Fact p.Prime]

def subspace (J: Type): Submodule (ZMod p) ((J → P) → ZMod p) where
  carrier:={v | ∃ w ∈ D.kernel J,D.code w = v}
  zero_mem' :=⟨1,(D.kernel J).one_mem,funext fun _ => D.zero⟩
  add_mem' :=by
    rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,(D.kernel J).mul_mem hu hv,D.code_mul hu hv⟩
  smul_mem' :=by
    rintro c a ⟨u,hu,rfl⟩
    exact ⟨u ^ c.val,(D.kernel J).pow_mem hu _,by
      rw [D.code_pow hu,← Nat.cast_smul_eq_nsmul (R:=ZMod p),ZMod.natCast_zmod_val]⟩

theorem retract (J: Type) :
    ∃ g: ((J → P) → ZMod p) → words P J,(∀ x,g x ∈ D.kernel J) ∧
      (∀ x y,g (x+y) = g x * g y) ∧ ∀ w ∈ D.kernel J,g (D.code w) = w:=by
  let S:=D.subspace J
  obtain ⟨T,hT⟩:=S.exists_isCompl
  let r:=S.projectionOnto T hT
  choose g hg he using fun x => (show ∃ w ∈ D.kernel J,D.code w = (r x).val from (r x).property)
  refine ⟨g,hg,?_,?_⟩
  · intro x y
    apply D.code_inj (hg _) ((D.kernel J).mul_mem (hg _) (hg _))
    rw [D.code_mul (hg _) (hg _),he,he,he,map_add]
    rfl
  · intro w hw
    apply D.code_inj (hg _) hw
    rw [he]
    let b: S:=⟨_,w,hw,rfl⟩
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hT b)

end Layer
end PrimeLift

/- # One lift solving the scalar embedding problems simultaneously -/

namespace PrimeLift
namespace Layer
variable {p: ℕ} [Fact p.Prime] {Γ P Q J: Type} [Group Γ] [TopologicalSpace Γ]
    [Group P] [Group Q] (D: Layer p P Q)

omit [Fact p.Prime] in
theorem corrected_product {x y z a b c: words P J}
    (hb: b ∈ D.kernel J) (h: x * y * z⁻¹ * c = a * b) :
    c⁻¹ * z = a⁻¹ * x * (b⁻¹ * y):=by
  symm
  calc
    _ = b⁻¹ * (a⁻¹ * x) * y:=by
      rw [← mul_assoc,D.commute ((D.kernel J).inv_mem hb) (a⁻¹ * x)]
    _ = (a*b)⁻¹ * (x*y):=by group
    _ = c⁻¹ * z:=by rw [← h]; group

theorem correct [Finite P] [Finite J] (f: Γ → words P J) (hf: IsLocallyConstant f)
    (herr: ∀ a b,err f a b ∈ D.kernel J)
    (hz: ∀ x: J → P,obstruction D.z (fun a => (f a).val x) = 0) :
    ∃ F: Γ →* words P J,IsLocallyConstant F ∧
      ∀ a x,D.π ((F a).val x) = D.π ((f a).val x):=by
  choose u hu he using fun x => (obstruction_zero _ _).mp (hz x)
  let t (a: Γ) (x: J → P):=u x a
  have ht: IsLocallyConstant t:=locally_constant_pi hu
  obtain ⟨g,hg,ha,hr⟩:=D.retract J
  let c (a: Γ):=g (t a)
  have hh (a b: Γ): err f a b * c (a*b) = c a * c b:=by
    have h: D.code (err f a b) + t (a*b) = t a + t b:=by
      funext x
      exact eq_sub_iff_add_eq.mp (he x a b)
    have e:=congrArg g h
    rw [ha,hr _ (herr _ _),ha] at e
    exact e
  let F: Γ →* words P J:=
    MonoidHom.mk' (fun a => (c a)⁻¹ * f a) (fun a b => D.corrected_product (hg _) (hh a b))
  refine ⟨F,(ht.comp g).comp₂ hf (fun a b => a⁻¹ * b),fun a x => ?_⟩
  change D.π (((g (t a)).val x)⁻¹ * (f a).val x) = _
  rw [map_mul,map_inv,hg _ x,inv_one,one_mul]

end Layer
end PrimeLift

namespace PrimeLift

variable {T Γ P I B: Type} [Group Γ] [TopologicalSpace Γ] [Group P] {p: ℕ}

variable [Fact p.Prime]

theorem words_p_group [Finite P] (h: IsPGroup p P) (I: Type): IsPGroup p (words P I):=by
  have hf: IsPGroup p ((I → P) → P):=by
    obtain ⟨k,hk⟩:=IsPGroup.iff_card.mp h
    intro f
    refine ⟨k,?_⟩
    funext x
    rw [Pi.pow_apply,← hk]
    exact pow_card_eq_one'
  exact hf.to_subgroup _

open Finset

abbrev Cycle (m: ℕ):=Multiplicative (ZMod m)
def gen (m: ℕ): Cycle m:=Multiplicative.ofAdd 1

variable {P Q: Type} [Group P] [Group Q] {p m: ℕ} [hp: Fact p.Prime]

theorem cycle_card (m: ℕ): Nat.card (Cycle m) = m:=Nat.card_zmod m

theorem central_prime [Finite P] [Nontrivial P] (hP: IsPGroup p P) :
    ∃ Z: Subgroup P,Z ≤ Subgroup.center P ∧ Nat.card Z = p:=by
  have hc:=hP.center_nontrivial
  obtain ⟨k,hk,he⟩:=(hP.to_subgroup _).nontrivial_iff_card.mp hc
  let: Fintype (Subgroup.center P):=Fintype.ofFinite _
  obtain ⟨a,ha⟩:=exists_prime_orderOf_dvd_card (G:=Subgroup.center P) p
    (by rw [← Nat.card_eq_fintype_card,he]; exact dvd_pow_self p hk.ne')
  refine ⟨Subgroup.zpowers a.val,Subgroup.zpowers_le.mpr a.property,?_⟩
  simpa only [Nat.card_zpowers,Subgroup.orderOf_coe] using ha

theorem normal_central {Z: Subgroup P} (hZ: Z ≤ Subgroup.center P): Z.Normal:=by
  exact ⟨fun a ha b => by rw [Subgroup.mem_center_iff.mp (hZ ha) b,mul_inv_cancel_right]; exact ha⟩

theorem smaller [Finite P] (Z: Subgroup P) [Z.Normal] (hz: Nat.card Z = p) :
    Nat.card (P ⧸ Z) < Nat.card P:=by
  have eq:=Z.card_eq_card_quotient_mul_card_subgroup
  rw [hz] at eq
  rw [eq]
  exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt

end PrimeLift

/- # From an absolute Galois epimorphism to the conjecture's realization type -/

namespace InverseGalois
open IntermediateField
universe u v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/InverseGalois.inverse_galois_problem.variants.complex_rational_functions.R1.lean#L1695-L1709 (via LTS Wiki)
theorem realizable_of_closed_quotient {K L: Type u} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {G: Type v} [Group G]
    (f: (L ≃ₐ[K] L) →* G) (onto: Function.Surjective f)
    (closed: IsClosed (f.ker: Set (L ≃ₐ[K] L))) :
    IsRealizable K G:=by
  let H: ClosedSubgroup (L ≃ₐ[K] L):=⟨f.ker,closed⟩
  let: H.toSubgroup.Normal:=f.normal_ker
  exact ⟨⟨{
    L:=fixedField H.toSubgroup
    to_field:=inferInstance
    to_algebra:=inferInstance
    to_isGalois:=inferInstance
    iso:=(QuotientGroup.quotientKerEquivOfSurjective f onto).symm.trans
      (InfiniteGalois.normalAutEquivQuotient H)
  }⟩⟩

end InverseGalois

namespace PrimeLift
open InverseGalois

abbrev Omega:=AlgebraicClosure ℚ
abbrev Absolute:=Gal(Omega/ℚ)

instance absolute_galois: IsGalois ℚ Omega:=by
  have h (K: Type) [Field K] [CharZero K]: IsGalois K (AlgebraicClosure K):=inferInstance
  have a:=h ℚ
  have e: (AlgebraicClosure.instAlgebra (R:=ℚ) (k:=ℚ)) = (inferInstance: Algebra ℚ Omega):=
    Subsingleton.elim _ _
  rw [e] at a
  exact a

theorem by_quotient {G: Type*} [Group G] (ρ: Absolute →* G)
    (hρ: IsLocallyConstant ρ) (ho: Function.Surjective ρ): IsRealizable ℚ G:=
  realizable_of_closed_quotient ρ ho (hρ.isClosed_fiber 1)

end PrimeLift

/- # Geometric points above finite values of a parameter -/

namespace RegularProducts
open Polynomial
variable {A B K Ω: Type} [CommRing A] [CommRing B] [Field K] [Field Ω] [IsAlgClosed Ω]

theorem point_lift [IsDomain A] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] [Algebra A Ω] [FaithfulSMul A Ω]: Nonempty (B →ₐ[A] Ω):=
  ⟨IsAlgClosed.lift⟩

theorem extend_point [IsDomain A] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] (e: A →+* Ω) :
    ∃ F: B →+* Ω,∀ a,F (algebraMap A B a) = e a:=by
  let P:=RingHom.ker e
  let: P.IsPrime:=RingHom.ker_isPrime e
  have hP: RingHom.ker (algebraMap A B) ≤ P:=by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)]
    exact bot_le
  obtain ⟨Q,hQ,hl⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P hP
  let: Q.LiesOver P:=(Ideal.liesOver_iff _ _).mpr hl.symm
  let: Algebra (A ⧸ P) Ω:=e.kerLift.toAlgebra
  let: FaithfulSMul (A ⧸ P) Ω:=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective e)
  obtain ⟨f⟩:=point_lift (A:=A ⧸ P) (B:=B ⧸ Q) (Ω:=Ω)
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q),fun a => ?_⟩
  exact f.commutes (Ideal.Quotient.mk P a)

end RegularProducts

/- # Transitivity on geometric points for a compact group with discrete orbits -/

namespace PrimeLift
open Polynomial MulAction

variable {G B k: Type} [Group G] [CommRing B] [CommRing k] [MulSemiringAction G B]

theorem agreement_map (u v: B →+* k) (h: ∀ b: B,(∀ g: G,g • b = b) → u b = v b)
    (f: B[X]) (hf: ∀ g: G,g • f = f): f.map u = f.map v:=by
  ext i
  rw [coeff_map,coeff_map]
  exact h _ fun g => by rw [← coeff_smul,hf]

variable [TopologicalSpace G] [CompactSpace G] [IsDomain k]

theorem agreement_orbit (u v: B →+* k) (h: ∀ b: B,(∀ g: G,g • b = b) → u b = v b)
    (b: B) (hc: IsLocallyConstant fun g: G => g • b) :
    ∃ g: G,u (g • b) = v b:=by
  classical
  let: Fintype (orbit G b):=hc.range_finite.fintype
  let F:=∏ a: orbit G b,(X - C a.val)
  have hf (g: G): g • F = F:=by
    unfold F
    rw [Polynomial.smul_eq_map B g,Polynomial.map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun a => ?_
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have he: (F.map u).eval (v b) = 0:=by
    rw [agreement_map u v h F hf]
    unfold F
    rw [Polynomial.map_prod,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨b,mem_orbit_self b⟩: orbit G b)) (by simp)
  unfold F at he
  simp only [Polynomial.map_prod,eval_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,eval_sub,eval_X,eval_C] at he
  obtain ⟨a,_,ha⟩:=Finset.prod_eq_zero_iff.mp he
  obtain ⟨g,hg⟩:=a.property
  exact ⟨g,(congrArg u hg).trans (sub_eq_zero.mp ha).symm⟩

omit [CompactSpace G] in
theorem lc_polynomial (hc: ∀ b: B,IsLocallyConstant fun g: G => g • b) (f: B[X]) :
    IsLocallyConstant fun g: G => g • f:=by
  induction f using Polynomial.induction_on' with
  | add f g a b =>
    simp only [smul_add]
    exact a.comp₂ b (· + ·)
  | monomial i b =>
    simp only [← C_mul_X_pow_eq_monomial,smul_mul',smul_C,smul_pow',smul_X]
    exact (hc b).comp fun x => C x * X ^ i

theorem point_transitive (hc: ∀ b: B,IsLocallyConstant fun g: G => g • b)
    (u v: B →+* k) (h: ∀ b: B,(∀ g: G,g • b = b) → u b = v b) :
    ∃ g: G,∀ b,u (g • b) = v b:=by
  classical
  let T (b: B):={g: G | u (g • b) = v b}
  have hT (b: B): IsClosed (T b):=((hc b).comp u).isClosed_fiber _
  suffices he: ∀ s: Finset B,(Set.univ ∩ ⋂ b ∈ s,T b).Nonempty by
    obtain ⟨g,_,hg⟩:=isCompact_univ.inter_iInter_nonempty T hT he
    exact ⟨g,Set.mem_iInter.mp hg⟩
  intro s
  let e:=Fintype.equivFin s
  let f:=∑ b: s,C b.val * X ^ (e b).val
  have hf (b: s): f.coeff (e b).val = b.val:=by
    simp [f,Fin.val_inj]
  obtain ⟨g,hg⟩:=agreement_orbit (mapRingHom u) (mapRingHom v)
    (agreement_map u v h) f (lc_polynomial hc f)
  refine ⟨g,Set.mem_univ _,Set.mem_iInter₂.mpr fun b hb => ?_⟩
  change (g • f).map u = f.map v at hg
  have hh:=congrArg (fun p: k[X] => p.coeff (e ⟨b,hb⟩).val) hg
  change u (g • b) = v b
  simpa only [coeff_map,coeff_smul,hf] using hh

end PrimeLift

/- # Residue maps on the absolute integers,and lifts of Frobenius -/

namespace PrimeLift
open NumberField IntermediateField

instance prime_fact (q: Nat.Primes): Fact q.val.Prime:=⟨q.property⟩

abbrev Integers:=𝓞 Omega
abbrev Residue (q: Nat.Primes):=AlgebraicClosure (ZMod q.val)
abbrev Good (p: ℕ):={q: Nat.Primes // p ∣ q.val - 1}

theorem locally_constant_action {G X: Type} [Group G] [MulAction G X]
    [TopologicalSpace G] [IsTopologicalGroup G] (x: X)
    (h: IsOpen (MulAction.stabilizer G x: Set G)) :
    IsLocallyConstant fun g: G => g • x:=by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have H:=h.preimage (continuous_const.mul continuous_id: Continuous fun a => g⁻¹ * a)
  exact (H.eventually_mem (x:=g) (by simp)).mono fun a ha =>
    (inv_smul_eq_iff.mp (show g⁻¹ • a • x = x by rw [← mul_smul]; exact ha))

theorem lc_omega (x: Omega): IsLocallyConstant fun g: Absolute => g x:=
  locally_constant_action x (stabilizer_isOpen_of_isIntegral x)

theorem lc_integers (x: Integers): IsLocallyConstant fun g: Absolute => g • x:=by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  exact ((lc_omega x).eventually_eq g).mono fun a ha => RingOfIntegers.ext ha

theorem fixed_integer (x: Integers) (h: ∀ g: Absolute,g • x = x) :
    ∃ a: ℤ,(a: Integers) = x:=by
  have hmem: (x: Omega) ∈ (⊥ : IntermediateField ℚ Omega):=by
    rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
    exact fun g _ => congrArg RingOfIntegers.val (h g)
  obtain ⟨a,ha⟩:=mem_bot.mp hmem
  have hi: IsIntegral ℤ a:=IsIntegral.tower_bot (algebraMap ℚ Omega).injective
    (by rw [ha]; exact x.property)
  obtain ⟨z,hz⟩:=IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨z,RingOfIntegers.ext ?_⟩
  rw [← ha,← hz]
  simp

theorem exists_residue (q: Nat.Primes): Nonempty (Integers →+* Residue q):=by
  obtain ⟨v,_⟩:=RegularProducts.extend_point (B:=Integers) (algebraMap ℤ (Residue q))
  exact ⟨v⟩

noncomputable def residue (q: Nat.Primes): Integers →+* Residue q:=
  (exists_residue q).some

theorem lift_frobenius (q: Nat.Primes) :
    ∃ g: Absolute,∀ x,residue q (g • x) = residue q x ^ q.val:=by
  let v:=(frobenius (Residue q) q.val).comp (residue q)
  apply point_transitive lc_integers (residue q) v
  intro b hb
  obtain ⟨z,rfl⟩:=fixed_integer b hb
  rw [map_intCast,map_intCast]

end PrimeLift

/- # Lifting a finite-level residue condition through the absolute Galois group -/

namespace PrimeLift
open NumberField IntermediateField

abbrev FieldPart:=IntermediateField ℚ Omega

theorem lift_with_residue (K: FieldPart) [Normal ℚ K] (s: Gal(K/ℚ))
    {k: Type} [Field k] (v w: Integers →+* k)
    (h: ∀ (g: Absolute),AlgEquiv.restrictNormalHom K g = s →
      ∀ x: Integers,(x: Omega) ∈ K → v (g • x) = w x) :
    ∃ g: Absolute,AlgEquiv.restrictNormalHom K g = s ∧ ∀ x,v (g • x) = w x:=by
  obtain ⟨a,ha⟩:=AlgEquiv.restrictNormalHom_surjective Omega s
  let H:=K.fixingSubgroup
  let: CompactSpace H:=isCompact_iff_compactSpace.mp
    (InfiniteGalois.fixingSubgroup_isClosed K).isCompact
  have hc (x: Integers): IsLocallyConstant fun g: H => g • x:=
    (lc_integers x).comp_continuous continuous_subtype_val
  let u:=v.comp (MulSemiringAction.toRingHom Absolute Integers a)
  have he (x: Integers) (hx: ∀ g: H,g • x = x): u x = w x:=by
    apply h a ha x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K,mem_fixedField_iff]
    exact fun g hg => congrArg RingOfIntegers.val (hx ⟨g,hg⟩)
  obtain ⟨b,hb⟩:=point_transitive hc u w he
  refine ⟨a*b.val,?_,fun x => by rw [mul_smul]; exact hb x⟩
  have hm: b.val ∈ (AlgEquiv.restrictNormalHom K (K₁:=Omega) (F:=ℚ)).ker:=by
    rw [K.restrictNormalHom_ker]; exact b.property
  rw [map_mul,MonoidHom.mem_ker.mp hm,mul_one,ha]

theorem lc_hom_of_open_ker {G H: Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] (f: G →* H) (h: IsOpen (f.ker: Set G)): IsLocallyConstant f:=by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have H:=h.preimage (continuous_const.mul continuous_id: Continuous fun a => g⁻¹ * a)
  refine (H.eventually_mem (x:=g) (by simp)).mono fun a ha => ?_
  have h' : f (g⁻¹ * a) = 1:=ha
  rw [map_mul,map_inv,inv_mul_eq_one] at h'
  exact h'.symm

theorem lc_restrict (K: FieldPart) [FiniteDimensional ℚ K] [Normal ℚ K] :
    IsLocallyConstant (AlgEquiv.restrictNormalHom K: Absolute →* Gal(K/ℚ)):=
  lc_hom_of_open_ker _ (by rw [K.restrictNormalHom_ker]; exact K.fixingSubgroup_isOpen)

def Inert (q: Nat.Primes) (g: Absolute): Prop:=
  ∀ x: Integers,residue q (g • x) = residue q x

noncomputable def sigma (q: Nat.Primes): Absolute:=(lift_frobenius q).choose

theorem sigma_frob (q: Nat.Primes) (x: Integers) :
    residue q (sigma q • x) = residue q x ^ q.val:=
  (lift_frobenius q).choose_spec x

end PrimeLift

/- # Finite support of inertia on continuous finite quotients -/

namespace PrimeLift
open NumberField

theorem finite_zero_primes (x: Integers) (hx: x ≠ 0) :
    {q: Nat.Primes | residue q x = 0}.Finite:=by
  obtain ⟨a,d,hd,he⟩:=IsAlgebraic.exists_smul_eq_mul (1: Integers)
    (Algebra.IsIntegral.isIntegral (R:=ℤ) x).isAlgebraic (mem_nonZeroDivisors_of_ne_zero hx)
  refine ((Set.finite_Iic d.natAbs).preimage (f:=fun q: Nat.Primes => q.val)
    Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro q hq
  have h: (d: Residue q) = 0:=by
    have hf:=congrArg (residue q) he
    simpa [zsmul_eq_mul,show residue q x = 0 from hq] using hf
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
    (Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff _ q.val d).mp h))

theorem integer_multiple (x: Omega) :
    ∃ (d: ℤ) (a: Integers),d ≠ 0 ∧ d * x = (a: Omega):=by
  obtain ⟨d,hd⟩:=IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) x (Algebra.IsIntegral.isIntegral (R:=ℚ) x)
  rw [Submonoid.smul_def,zsmul_eq_mul] at hd
  exact ⟨d,⟨_,hd⟩,nonZeroDivisors.ne_zero d.property,rfl⟩

theorem integer_ext {g: Absolute} (h: ∀ a: Integers,g • a = a): g = 1:=by
  ext x
  obtain ⟨d,a,hd,he⟩:=integer_multiple x
  apply mul_left_cancel₀ (show (d: Omega) ≠ 0 from Int.cast_ne_zero.mpr hd)
  change (d: Omega) * g x = d * x
  rw [← map_intCast g d,← map_mul,he,map_intCast,he]
  exact congrArg RingOfIntegers.val (h a)

theorem finite_ramification {X: Type} (f: Absolute → X) (hf: IsLocallyConstant f) :
    {q: Nat.Primes | ∃ g,Inert q g ∧ f g ≠ f 1}.Finite:=by
  classical
  let I:={z: Integers × Integers // z.1 ≠ z.2}
  let U (i: I):={g: Absolute | g • i.val.1 = i.val.2}
  have hc:=(hf.isOpen_fiber (f 1)).isClosed_compl.isCompact
  have hs: {g | f g = f 1}ᶜ ⊆ ⋃ i,U i:=by
    intro g hg
    have hn: ¬ ∀ x: Integers,g • x = x:=fun h => hg (congrArg f (integer_ext h))
    obtain ⟨x,hx⟩:=not_forall.mp hn
    exact Set.mem_iUnion.mpr ⟨⟨(x,g • x),Ne.symm hx⟩,rfl⟩
  obtain ⟨s,hs⟩:=hc.elim_finite_subcover U (fun i => (lc_integers _).isOpen_fiber _) hs
  refine (s.finite_toSet.biUnion (fun i _ => finite_zero_primes (i.val.1 - i.val.2)
    (sub_ne_zero.mpr i.property))).subset ?_
  rintro q ⟨g,hg,h⟩
  obtain ⟨i,hi,he⟩:=Set.mem_iUnion₂.mp (hs h)
  refine Set.mem_iUnion₂.mpr ⟨i,hi,?_⟩
  change residue q (i.val.1 - i.val.2) = 0
  rw [map_sub,← show g • i.val.1 = i.val.2 from he,hg i.val.1,sub_self]

end PrimeLift

/- # First-order coordinates at a nonzero prime of a Dedekind domain -/

namespace TameInertia
variable {A: Type} [CommRing A]

theorem cancel_unit (P: Ideal A) [hm: P.IsMaximal] {a x: A} (ha: a ∉ P)
    (n: ℕ) (h: a * x ∈ P^n): x ∈ P^n:=by
  have ht: P ⊔ Ideal.span {a} = ⊤ :=by
    by_contra hn
    have he:=hm.eq_of_le hn (show P ≤ P ⊔ Ideal.span {a} from le_sup_left)
    exact ha ((P.span_singleton_le_iff_mem).mp (he.symm ▸ le_sup_right))
  have h1: 1 ∈ P^n ⊔ Ideal.span {a}:=by
    rw [Ideal.pow_sup_eq_top ht]; exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h1
  obtain ⟨b,rfl⟩:=Ideal.mem_span_singleton.mp hv
  rw [show x = x*(u+a*b) by rw [he,mul_one],mul_add,show x*(a*b) = b*(a*x) by ring]
  exact (P^n).add_mem ((P^n).mul_mem_left x hu) ((P^n).mul_mem_left b h)

structure Parameter (P: Ideal A) where
  t: A
  mem: t ∈ P
  out: t ∉ P^2
  lift: ∀ x ∈ P,∃ a: A,x-a*t ∈ P^2

theorem parameter [IsDedekindDomain A] (P: Ideal A) [hm: P.IsMaximal] (hP: P ≠ ⊥) :
    Nonempty (Parameter P):=by
  have hn: P ≠ 0:=hP
  obtain ⟨t,ht⟩:=IsDedekindDomain.exists_sup_span_eq
    (show P^2 ≤ P from Ideal.pow_le_self (by decide)) (pow_ne_zero _ hn)
  have he: t ∈ P:=(P.span_singleton_le_iff_mem).mp (le_sup_right.trans ht.le)
  refine ⟨⟨t,he,?_,?_⟩⟩
  · intro h
    rw [sup_eq_left.mpr ((P^2).span_singleton_le_iff_mem.mpr h),pow_two] at ht
    have he: P = 1:=mul_left_cancel₀ hn (ht.trans (mul_one P).symm)
    exact hm.ne_top (he.trans Ideal.one_eq_top)
  · intro x hx
    obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp (ht.symm ▸ hx: x ∈ P^2 ⊔ Ideal.span {t})
    obtain ⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hv
    exact ⟨a,by rw [← he,mul_comm a,add_sub_cancel_right]; exact hu⟩

theorem Parameter.unique {P: Ideal A} [P.IsMaximal] (u: Parameter P)
    {x a b: A} (ha: x - a*u.t ∈ P^2) (hb: x - b*u.t ∈ P^2): a-b ∈ P:=by
  by_contra h
  apply u.out
  apply cancel_unit P h
  rw [show (a-b)*u.t = (x-b*u.t)-(x-a*u.t) by ring]
  exact (P^2).sub_mem hb ha

end TameInertia

/- # Scalar action on the cotangent line -/

namespace TameInertia
variable {A G: Type} [CommRing A] [Group G] [MulSemiringAction G A] {P: Ideal A}

def TrivialResidue (P: Ideal A) (g: G): Prop:=∀ x: A,g • x - x ∈ P

def First (P: Ideal A) (g: G) (a: A): Prop:=∀ x ∈ P,g • x - a*x ∈ P^2

theorem power_mem {g: G} (h: ∀ x ∈ P,g • x ∈ P) {n: ℕ} {x: A}
    (hx: x ∈ P^n): g • x ∈ P^n:=by
  let f:=MulSemiringAction.toRingHom G A g
  have hm: P.map f ≤ P:=Ideal.map_le_iff_le_comap.mpr (fun x hx => h x hx)
  have hm' : (P^n).map f ≤ P^n:=by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hm n
  exact hm' (Ideal.mem_map_of_mem f hx)

theorem TrivialResidue.mem {g: G} (h: TrivialResidue P g) (x: A) (hx: x ∈ P) :
    g • x ∈ P:=by simpa using P.add_mem (h x) hx

theorem TrivialResidue.first (u: Parameter P) {g: G} (h: TrivialResidue P g) :
    ∃ a: A,First P g a:=by
  obtain ⟨a,ha⟩:=u.lift _ (h.mem u.t u.mem)
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨b,hb⟩:=u.lift _ hx
  have he: g • x - a*x =
      g • (x-b*u.t) - a*(x-b*u.t) + (g • b-b)*(g • u.t) + b*(g • u.t - a*u.t):=by
    rw [smul_sub,smul_mul']
    ring
  rw [he]
  have hm: (g • b-b)*(g • u.t) ∈ P^2:=by
    rw [pow_two]
    exact Ideal.mul_mem_mul (h b) (h.mem _ u.mem)
  exact (P^2).add_mem ((P^2).add_mem ((P^2).sub_mem (power_mem h.mem hb)
    ((P^2).mul_mem_left _ hb)) hm) ((P^2).mul_mem_left _ ha)

theorem First.mul {g f: G} {a b: A} (ha: First P g a) (hb: First P f b)
    (hf: TrivialResidue P f): First P (g*f) (a*b):=by
  intro x hx
  rw [mul_smul,show g • f • x - a*b*x =
    (g • f • x - a*(f • x)) + a*(f • x - b*x) by ring]
  exact (P^2).add_mem (ha _ (hf.mem _ hx)) ((P^2).mul_mem_left _ (hb _ hx))

theorem First.one: First P (1: G) 1:=by
  intro x hx
  simp

theorem First.conjugate {g f s: G} {a: A} (ha: First P g a)
    (hs: ∀ x: A,s • x ∈ P ↔ x ∈ P) (he: s*g = f*s): First P f (s • a):=by
  intro y hy
  let x:=s⁻¹ • y
  have heq: s • x = y:=smul_inv_smul _ _
  have hx: x ∈ P:=(hs _).mp (heq.symm ▸ hy)
  have hm:=power_mem (fun x hx => (hs x).mpr hx) (ha _ hx)
  rwa [smul_sub,smul_mul',← mul_smul,he,mul_smul,heq] at hm

end TameInertia

/- # A finite automorphism trivial on the first two layers -/

namespace TameInertia
variable {A G: Type} [CommRing A] [Group G] [MulSemiringAction G A] {P: Ideal A}
    {g: G}

theorem improves (ht: TrivialResidue P g) (hf: First P g 1)
    (n: ℕ) (x: A) (h: x ∈ P^n): g • x - x ∈ P^(n+1):=by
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
    (ht: TrivialResidue P g) (hf: First P g 1)
    {m: ℕ} (hm: (m: A) ∉ P) (he: g^m = 1) (x: A): g • x = x:=by
  have h (n: ℕ) (a: A): g • a-a ∈ P^n:=by
    induction n generalizing a with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      have step (j: ℕ): g^j • a - a - j * (g • a - a) ∈ P^(n+1):=by
        induction j with
        | zero => simp
        | succ j hj =>
          have hs: g^j • a - a ∈ P^n:=by
            have hh:=Ideal.pow_le_pow_right (I:=P) (Nat.le_succ n) hj
            simpa using (P^n).add_mem hh ((P^n).mul_mem_left (j: A) (ih a))
          have hi:=improves ht hf _ _ hs
          rw [smul_sub] at hi
          rw [pow_succ' g,mul_smul,Nat.cast_succ,show g • g^j • a - a - (j+1:A)*(g • a-a) =
            (g • g^j • a-g • a-(g^j • a-a))+(g^j • a-a-j*(g • a-a)) by ring]
          exact (P^(n+1)).add_mem hi hj
      have h' :=step m
      rw [he,one_smul,sub_self,zero_sub,Ideal.neg_mem_iff] at h'
      exact cancel_unit _ hm _ h'
  have hx: g • x-x ∈ ⨅ n: ℕ,P^n:=by simpa only [Submodule.mem_iInf] using (fun n => h n x)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ ‹P.IsMaximal›.ne_top,Ideal.mem_bot] at hx
  exact sub_eq_zero.mp hx

end TameInertia

/- # Cyclicity of tame inertia and the Frobenius action -/

namespace TameInertia
variable {A G k: Type} [CommRing A] [IsDedekindDomain A]
    [Group G] [MulSemiringAction G A] [FaithfulSMul G A] [Field k]

theorem cyclic (v: A →+* k) (hP: RingHom.ker v ≠ ⊥)
    (J: Subgroup G) [Finite J] (hj: (Nat.card J: k) ≠ 0)
    (ht: ∀ g ∈ J,∀ a: A,v (g • a) = v a) :
    IsCyclic J ∧ ∀ (q: ℕ),0 < q → ∀ s: G,(∀ a: A,v (s • a) = v a ^ q) →
      ∀ g: J,∀ f: J,s*g.val = f.val*s → f = g^q:=by
  let P:=RingHom.ker v
  have hp: P.IsMaximal:=(RingHom.ker_isPrime v).isMaximal hP
  obtain ⟨u⟩:=parameter P hP
  have hr (g: J): TrivialResidue P g.val:=
    fun x => by change v _ = 0; rw [map_sub,ht _ g.property,sub_self]
  choose a ha using fun g: J => (hr g).first u
  have hu {g: G} {b c: A} (hb: First P g b) (hc: First P g c): v b = v c:=
    sub_eq_zero.mp ((map_sub v b c).symm.trans (u.unique (hb u.t u.mem) (hc u.t u.mem)))
  let χ: J →* k:={
    toFun:=fun g => v (a g)
    map_one' :=(hu (ha 1) First.one).trans (map_one v)
    map_mul' :=fun g f =>
      (hu (ha (g*f)) ((ha g).mul (ha f) (hr f))).trans (map_mul v _ _) }
  have hk (g: J) (h: χ g = 1): g = 1:=by
    have h1: First P g.val 1:=by
      intro x hx
      have hv: a g - 1 ∈ P:=by
        change v (a g - 1) = 0
        rw [map_sub,map_one,show v (a g) = 1 from h,sub_self]
      rw [show g.val • x - 1*x = (g.val • x - a g*x) + (a g - 1)*x by ring,pow_two]
      exact (P*P).add_mem (by rw [← pow_two]; exact ha g x hx) (Ideal.mul_mem_mul hv hx)
    have hn: (Nat.card J: A) ∉ P:=fun e =>
      hj ((map_natCast v _).symm.trans e)
    have he: g.val ^ Nat.card J = 1:=
      congrArg Subtype.val (show g ^ Nat.card J = 1 from pow_card_eq_one')
    exact Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α:=A) fun x =>
      (finite_order (hr g) h1 hn he x).trans (one_smul G x).symm)
  have hin: Function.Injective χ:=by
    intro g f he
    apply mul_inv_eq_one.mp
    apply hk
    rw [map_mul,he,← map_mul,mul_inv_cancel,map_one]
  refine ⟨isCyclic_of_injective_ringHom χ hin,?_⟩
  intro q hq s hs g f he
  have hs' (x: A): s • x ∈ P ↔ x ∈ P:=by
    change v (s • x) = 0 ↔ v x = 0
    rw [hs,pow_eq_zero_iff hq.ne']
  apply hin
  rw [map_pow]
  exact (hu (ha f) ((ha g).conjugate hs' he)).trans (hs _)

end TameInertia

/- # The smallest finite Galois field carrying a locally constant homomorphism -/

namespace PrimeLift
open NumberField IntermediateField

noncomputable abbrev restrict (K: FieldPart) [Normal ℚ K]: Absolute →* Gal(K/ℚ):=
  AlgEquiv.restrictNormalHom K

theorem field_for {B: Type} [Group B] (f: Absolute →* B) (hf: IsLocallyConstant f) :
    ∃ (K: FieldPart) (_: IsGalois ℚ K) (_: FiniteDimensional ℚ K)
      (ρ: Gal(K/ℚ) →* B),Function.Injective ρ ∧ ∀ g: Absolute,ρ (restrict K g) = f g:=by
  let H: ClosedSubgroup Absolute:=⟨f.ker,hf.isClosed_fiber 1⟩
  let: H.toSubgroup.Normal:=f.normal_ker
  let K:=fixedField H.toSubgroup
  have he: K.fixingSubgroup = f.ker:=InfiniteGalois.fixingSubgroup_fixedField H
  let: IsGalois ℚ K:=inferInstanceAs (IsGalois ℚ (fixedField H.toSubgroup))
  have hfd: FiniteDimensional ℚ K:=(InfiniteGalois.isOpen_iff_finite K).mp (by
    rw [he]; exact hf.isOpen_fiber 1)
  let e: Absolute ⧸ f.ker ≃* Gal(K/ℚ):=InfiniteGalois.normalAutEquivQuotient H
  let i:=e.symm.trans (QuotientGroup.quotientKerEquivRange f)
  refine ⟨K,inferInstance,hfd,f.range.subtype.comp i.toMonoidHom,
    Subtype.val_injective.comp i.injective,fun g => ?_⟩
  change (QuotientGroup.quotientKerEquivRange f (e.symm (e (QuotientGroup.mk g)))).val = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem integers_faithful (K: FieldPart) [FiniteDimensional ℚ K] :
    FaithfulSMul Gal(K/ℚ) (𝓞 K):=by
  let: NumberField K:=NumberField.of_module_finite ℚ K
  constructor
  intro a b h
  have he (x: 𝓞 K): a (x: K) = b (x: K):=congrArg RingOfIntegers.val (h x)
  ext x
  obtain ⟨r,s,_,hr⟩:=IsFractionRing.div_surjective (𝓞 K) x
  rw [← hr,map_div₀,map_div₀,he r,he s]

noncomputable abbrev inc (K: FieldPart):=algebraMap (𝓞 K) Integers

theorem inc_equivariant (K: FieldPart) [Normal ℚ K] (g: Absolute) (x: 𝓞 K) :
    inc K (restrict K g • x) = g • inc K x:=
  RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply K g x)

theorem inc_range (K: FieldPart) (x: Integers) (hx: (x: Omega) ∈ K) :
    ∃ a: 𝓞 K,inc K a = x:=by
  let a: K:=⟨x,hx⟩
  have hi: IsIntegral ℤ a:=IsIntegral.tower_bot (algebraMap K Omega).injective x.property
  exact ⟨⟨a,hi⟩,rfl⟩

noncomputable abbrev at_field (K: FieldPart) (q: Nat.Primes): 𝓞 K →+* Residue q:=
  (residue q).comp (inc K)

theorem at_field_action (K: FieldPart) [Normal ℚ K] (q: Nat.Primes)
    (g: Absolute) (x: 𝓞 K) :
    at_field K q (restrict K g • x) = residue q (g • inc K x):=
  congrArg (residue q) (inc_equivariant K g x)

end PrimeLift

/- # Tame inertia in any locally constant finite image of the absolute Galois group -/

namespace PrimeLift
open NumberField IntermediateField

def inertia (q: Nat.Primes): Subgroup Absolute where
  carrier:={g | Inert q g}
  one_mem' :=fun x => by rw [one_smul]
  mul_mem' :=by
    intro a b ha hb x
    rw [mul_smul,ha _,hb _]
  inv_mem' :=by
    intro a ha x
    exact (ha (a⁻¹ • x)).symm.trans (by rw [smul_inv_smul])

theorem conjugate_inert {q: Nat.Primes} {a: Absolute} (h: Inert q a) :
    Inert q (sigma q * a * (sigma q)⁻¹):=by
  intro x
  rw [mul_smul,mul_smul,sigma_frob,h _,← sigma_frob,smul_inv_smul]

theorem ker_residue_ne_bot {A k: Type} [CommRing A] [CharZero A] [Field k]
    (v: A →+* k) (q: ℕ) [CharP k q] (hq: q ≠ 0): RingHom.ker v ≠ ⊥ :=by
  intro h
  have hm: (q: A) ∈ RingHom.ker v:=by change v _ = 0; rw [map_natCast,CharP.cast_eq_zero k q]
  rw [h,Ideal.mem_bot] at hm
  exact Nat.cast_ne_zero.mpr hq hm

theorem absolute_cyclic {B: Type} [Group B] [Finite B] (f: Absolute →* B)
    (hf: IsLocallyConstant f) (q: Nat.Primes) (h: ¬ q.val ∣ Nat.card B) :
    (∃ t: Absolute,Inert q t ∧ ∀ g: Absolute,Inert q g →
      ∃ n: ℤ,(f t)^n = f g) ∧
    (∀ g: Absolute,Inert q g → f (sigma q) * f g = f g ^ q.val * f (sigma q)):=by
  obtain ⟨K,hg,hd,ρ,hρ,he⟩:=field_for f hf
  let: NumberField K:=NumberField.of_module_finite ℚ K
  let: FaithfulSMul Gal(K/ℚ) (𝓞 K):=integers_faithful K
  let J:=(inertia q).map (restrict K)
  have hn: (Nat.card J: Residue q) ≠ 0:=by
    intro hh
    exact h (((CharP.cast_eq_zero_iff _ q.val _).mp hh).trans
      (J.card_subgroup_dvd_card.trans (Subgroup.card_dvd_of_injective ρ hρ)))
  have ht (g: Gal(K/ℚ)) (hg: g ∈ J) (x: 𝓞 K) :
      at_field K q (g • x) = at_field K q x:=by
    obtain ⟨a,ha,rfl⟩:=hg
    rw [at_field_action]
    exact ha _
  obtain ⟨hc,hs⟩:=TameInertia.cyclic (at_field K q)
    (ker_residue_ne_bot _ q.val q.property.ne_zero) J hn ht
  constructor
  · obtain ⟨t,ht⟩:=IsCyclic.exists_generator (α:=J)
    obtain ⟨u,hu,heq⟩:=t.property
    refine ⟨u,hu,fun g h => ?_⟩
    let a: J:=⟨restrict K g,⟨g,h,rfl⟩⟩
    obtain ⟨n,en⟩:=Subgroup.mem_zpowers_iff.mp (ht a)
    have hh: (restrict K u)^n = restrict K g:=by rw [heq]; exact congrArg Subtype.val en
    exact ⟨n,by rw [← he,← he,← map_zpow,hh]⟩
  · intro g h
    let a: J:=⟨restrict K g,⟨g,h,rfl⟩⟩
    let b: J:=⟨restrict K (sigma q * g * (sigma q)⁻¹),
      ⟨_,conjugate_inert h,rfl⟩⟩
    have hσ (x: 𝓞 K): at_field K q (restrict K (sigma q) • x) =
        at_field K q x ^ q.val:=by rw [at_field_action,sigma_frob]; rfl
    have hcon: restrict K (sigma q)*a.val = b.val * restrict K (sigma q):=by
      unfold b a
      simp only [map_mul,map_inv,inv_mul_cancel_right]
    have hb:=hs q.val q.property.pos _ hσ a b hcon
    rw [hb] at hcon
    rw [← he,← he,← map_mul ρ,← map_pow ρ,← map_mul ρ]
    exact congrArg ρ hcon

end PrimeLift

/- # Conjugation and generators in a finite p-image -/

namespace PrimeLift

variable {B: Type} [Group B] {p: ℕ} [hp: Fact p.Prime]

theorem p_root_mem (hB: IsPGroup p B) (S: Subgroup B)
    {x: B} {i: ℤ} (hi: ¬ (p: ℤ) ∣ i) (h: x^i ∈ S): x ∈ S:=by
  have hc:=hp.out.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hi)
  have he: x ^ i.natAbs ∈ S:=by
    cases i with
    | ofNat n => exact (show x ^ n ∈ S by simpa using h)
    | negSucc n =>
      have h' : (x ^ (n+1))⁻¹ ∈ S:=by simpa using h
      exact S.inv_mem_iff.mp h'
  obtain ⟨y,hy⟩:=((hB.to_subgroup S).powEquiv hc).surjective ⟨_,he⟩
  have hx: y.val = x:=(hB.powEquiv hc).injective (congrArg Subtype.val hy)
  exact hx ▸ y.property

end PrimeLift

/- # Decomposition over a rational prime is generated by inertia and Frobenius -/

namespace PrimeLift
open NumberField IntermediateField

theorem frobenius_power {k: Type} [Field k] [Finite k]
    (q: ℕ) [Fact q.Prime] [CharP k q] (f: k →+* k) :
    ∃ n: ℕ,∀ x: k,f x = x ^ q^n:=by
  let: Algebra (ZMod q) k:=ZMod.algebra k q
  have comm (z: ZMod q): f (algebraMap (ZMod q) k z) = algebraMap (ZMod q) k z:=by
    obtain ⟨i,rfl⟩:=ZMod.ringHom_surjective (Int.castRingHom (ZMod q)) z
    change f (algebraMap (ZMod q) k (i: ZMod q)) = algebraMap (ZMod q) k (i: ZMod q)
    rw [map_intCast,map_intCast]
  let a: k →ₐ[ZMod q] k:={ f with commutes' :=comm }
  obtain ⟨n,hn⟩:=(FiniteField.bijective_frobeniusAlgHom_pow (ZMod q) k).surjective a
  refine ⟨n.val,fun x => ?_⟩
  change a x = _
  rw [← hn,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,ZMod.card,pow_iterate]

theorem residue_power {A k: Type} [CommRing A] [Field k] (v: A →+* k)
    [h: (RingHom.ker v).IsMaximal] [Finite (A ⧸ RingHom.ker v)]
    (q: ℕ) [Fact q.Prime] [CharP k q] (f: A →+* A)
    (hf: ∀ a: A,v a = 0 → v (f a) = 0) :
    ∃ n: ℕ,∀ a,v (f a) = v a ^ q^n:=by
  let P:=RingHom.ker v
  let: Field (A ⧸ P):=Ideal.Quotient.field P
  let: CharP (A ⧸ P) q:=v.kerLift.charP v.kerLift_injective q
  let r:=P.quotientMap (I:=P) f (fun a ha => hf a ha)
  obtain ⟨n,hn⟩:=frobenius_power q r
  refine ⟨n,fun a => ?_⟩
  have he:=congrArg v.kerLift (hn (Ideal.Quotient.mk P a))
  rwa [show r _ = Ideal.Quotient.mk P (f a) from rfl,map_pow,RingHom.kerLift_mk,
    RingHom.kerLift_mk] at he

theorem sigma_power (q: Nat.Primes) (n: ℕ) (x: Integers) :
    residue q (sigma q ^ n • x) = residue q x ^ (q.val ^ n):=by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_smul,sigma_frob,ih,← pow_mul,pow_succ]

theorem lift_inertia (K: FieldPart) [Normal ℚ K] (q: Nat.Primes)
    (s: Gal(K/ℚ)) (hs: ∀ a: 𝓞 K,at_field K q (s • a) = at_field K q a) :
    ∃ g: Absolute,Inert q g ∧ restrict K g = s:=by
  have hh (g: Absolute) (hg: restrict K g = s)
      (x: Integers) (hx: (x: Omega) ∈ K): residue q (g • x) = residue q x:=by
    obtain ⟨a,rfl⟩:=inc_range K x hx
    rw [← at_field_action,hg,hs]
    rfl
  obtain ⟨g,hg,h⟩:=lift_with_residue K s _ _ hh
  exact ⟨g,h,hg⟩

theorem decomposition (K: FieldPart) [Normal ℚ K] [FiniteDimensional ℚ K]
    (q: Nat.Primes) (s: Gal(K/ℚ))
    (hs: ∀ a: 𝓞 K,at_field K q a = 0 → at_field K q (s • a) = 0) :
    ∃ (g: Absolute) (n: ℕ),Inert q g ∧ restrict K (g * sigma q ^ n) = s:=by
  let: NumberField K:=NumberField.of_module_finite ℚ K
  have hm: (RingHom.ker (at_field K q)).IsMaximal:=
    (RingHom.ker_isPrime _).isMaximal (ker_residue_ne_bot _ q.val q.property.ne_zero)
  obtain ⟨n,hn⟩:=residue_power (at_field K q) q.val
    (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) s) hs
  let t:=restrict K (sigma q ^ n)
  have he (x: 𝓞 K): at_field K q (s • x) = at_field K q (t • x):=by
    unfold t
    rw [at_field_action,sigma_power]
    exact hn x
  obtain ⟨g,hg,h⟩:=lift_inertia K q (s*t⁻¹)
    (fun x => by rw [mul_smul,he,smul_inv_smul])
  exact ⟨g,n,hg,by rw [map_mul,h]; exact inv_mul_cancel_right _ _⟩

end PrimeLift

/- # Independence of the chosen residue map -/

namespace PrimeLift
open NumberField IntermediateField

theorem residue_conjugate (E: FieldPart) [IsGalois ℚ E] [FiniteDimensional ℚ E]
    (q: Nat.Primes) (v: 𝓞 E →+* Residue q) :
    ∃ s: Gal(E/ℚ),∀ x,at_field E q (s • x) = v x:=by
  have hc (x: 𝓞 E): IsLocallyConstant fun g: Gal(E/ℚ) => g • x:=
    fun _ => isOpen_discrete _
  apply point_transitive hc
  intro x hx
  have ha (g: Absolute): g • inc E x = inc E x:=by rw [← inc_equivariant,hx]
  obtain ⟨z,hz⟩:=fixed_integer _ ha
  have he: (z: 𝓞 E) = x:=by
    apply RingOfIntegers.ext
    apply (algebraMap E Omega).injective
    change (inc E (z: 𝓞 E): Omega) = (inc E x: Omega)
    rw [map_intCast,hz]
  rw [← he,map_intCast,map_intCast]

end PrimeLift

/- # Normalized sections and scalar factor sets -/

namespace PrimeLift

variable {p: ℕ} {Γ P Q: Type} [Group Γ] [Group P] [Group Q]

def Cocycle (c: Γ → Γ → ZMod p): Prop:=
  (∀ g,c 1 g = 0) ∧ (∀ g,c g 1 = 0) ∧
  ∀ g h t,c g h + c (g*h) t = c h t + c g (h*t)

def cob (u: Γ → ZMod p) (g h: Γ):=u g + u h - u (g*h)

namespace Layer
variable (D: Layer p P Q)

theorem err_ker (u: Γ →* Q) {f: Γ → P} (hf: ∀ a,D.π (f a) = u a) (a b: Γ) :
    D.π (err f a b) = 1:=by
  rw [err,map_mul,map_inv,map_mul,hf,hf,hf,map_mul,mul_inv_cancel]

theorem same (u: Γ →* Q) {f g: Γ → P} (hf: ∀ a,D.π (f a) = u a)
    (hg: ∀ a,D.π (g a) = u a) (a b: Γ) :
    D.z (err f a b) - D.z (err g a b) =
      cob (fun x => D.z (f x * (g x)⁻¹)) a b:=by
  let d (x: Γ):=f x * (g x)⁻¹
  have hd (x: Γ): D.π (d x) = 1:=by unfold d; rw [map_mul,map_inv,hf,hg,mul_inv_cancel]
  have hm: err f a b * d (a*b) = d a * d b * err g a b:=by
    have he: d a * d b * err g a b =
        d a * (d b * g a) * g b * (g (a*b))⁻¹:=by unfold err; group
    rw [he,D.central _ _ (hd b)]
    unfold d err
    group
  have he:=congrArg D.z hm
  rw [D.add _ _ (D.err_ker u hf a b) (hd _),
    D.add _ _ (by rw [map_mul,hd,hd,one_mul]) (D.err_ker u hg a b),
    D.add _ _ (hd a) (hd b)] at he
  change _ = D.z (d a) + D.z (d b) - D.z (d (a*b))
  rw [sub_eq_sub_iff_add_eq_add]
  exact he

theorem obstruction_same [TopologicalSpace Γ] {f g: Γ → P}
    (hf: IsLocallyConstant f) (hg: IsLocallyConstant g) (u: Γ →* Q)
    (he: ∀ a,D.π (f a) = u a) (he' : ∀ a,D.π (g a) = u a) :
    obstruction D.z f = obstruction D.z g:=by
  apply sub_eq_zero.mp
  unfold obstruction
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨_,hf.comp₂ hg (fun a b => D.z (a*b⁻¹)),D.same u he he'⟩

noncomputable def sec (a: Q): P:=by
  classical
  exact if a = 1 then 1 else (D.onto a).choose

@[simp] theorem sec_one: D.sec 1 = 1:=by simp [sec]

@[simp] theorem sec_spec (a: Q): D.π (D.sec a) = a:=by
  unfold sec
  split
  · subst a; exact map_one _
  · exact (D.onto a).choose_spec

end Layer
end PrimeLift

/- # Linear separation of multiplicative characters,allowing repetitions -/

namespace CrossedMatrices
open Finset
open scoped Classical

variable {I X k V: Type} [Fintype I] [Monoid X] [Field k] [AddCommGroup V] [Module k V]

theorem separate_aux (S: Submodule k V) (f: I → X →* k) (e: X →* k)
    (s: Finset I) (v: I → V)
    (hs: ∀ i,i ∉ s → f i ≠ e → v i = 0)
    (h: ∀ x: X,∑ i,f i x • v i ∈ S) :
    ∑ i,(if f i = e then v i else 0) ∈ S:=by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    convert h 1 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_one,one_smul]
    split
    · rfl
    · exact (hs i (notMem_empty _) ‹_›).symm
  | @insert a s ha ih =>
    by_cases he: f a = e
    · apply ih v _ h
      intro i hi hne
      exact hs i (by simp [hi,show i ≠ a from fun h => hne (h.symm ▸ he)]) hne
    obtain ⟨y,hy⟩: ∃ y,e y ≠ f a y:=by
      by_contra! heq
      exact he (MonoidHom.ext fun x => (heq x).symm)
    let w (i: I):=(f i y - f a y) • v i
    have hw (i: I) (hi: i ∉ s) (hne: f i ≠ e): w i = 0:=by
      by_cases heq: i = a
      · simp [w,heq]
      · simp [w,hs i (by simp [heq,hi]) hne]
    have hh (x: X): ∑ i,f i x • w i ∈ S:=by
      have hx:=S.sub_mem (h (x*y)) (S.smul_mem (f a y) (h x))
      rw [Finset.smul_sum,← Finset.sum_sub_distrib] at hx
      convert hx using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold w; rw [map_mul,smul_smul,mul_sub,sub_smul,mul_comm (f i x) (f a y),smul_smul]
    have H:=ih w hw hh
    have hx:=S.smul_mem ((e y-f a y)⁻¹) H
    rw [Finset.smul_sum] at hx
    convert hx using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rename_i hfi
      unfold w; rw [hfi,inv_smul_smul₀ (sub_ne_zero.mpr hy)]
    · rw [smul_zero]

theorem separate (S: Submodule k V) (f: I → X →* k) (e: X →* k) (v: I → V)
    (h: ∀ x: X,∑ i,f i x • v i ∈ S) :
    ∑ i,(if f i = e then v i else 0) ∈ S:=
  separate_aux S f e univ v (by simp) h

theorem separate_one (S: Submodule k V) (f: I → X →* k) (hf: Function.Injective f)
    (v: I → V) (h: ∀ x: X,∑ i,f i x • v i ∈ S) (j: I) :
    v j ∈ S:=by
  simpa [hf.eq_iff] using separate S f (f j) v h

end CrossedMatrices

/- # Local integrality at the finite places of a number field -/

namespace CrossedMatrices
open NumberField IsDedekindDomain
variable {E: Type} [Field E] [NumberField E]

abbrev Place (E: Type) [Field E]:=HeightOneSpectrum (𝓞 E)
noncomputable abbrev embed (E: Type) [Field E]:=algebraMap (𝓞 E) E
noncomputable abbrev whole (E: Type) [Field E]:=(embed E).range

noncomputable def localRing (v: Place E): Subring E:=
  ((v.valuation E).valuationSubring).toSubring

theorem local_iff (v: Place E) (x: E) :
    x ∈ localRing v ↔ v.valuation E x ≤ 1:=Iff.rfl

theorem local_embed (v: Place E) (a: 𝓞 E): embed E a ∈ localRing v:=
  v.valuation_le_one a

theorem whole_le (v: Place E): whole E ≤ localRing v:=by
  rintro x ⟨a,rfl⟩; exact local_embed v a

theorem local_global (x: E): x ∈ whole E ↔ ∀ v: Place E,x ∈ localRing v:=
  ⟨fun h v => whole_le v h,HeightOneSpectrum.mem_integers_of_valuation_le_one E x⟩

theorem local_finite (x: E): {v: Place E | x ∉ localRing v}.Finite:=by
  simp only [local_iff,not_le]
  exact HeightOneSpectrum.Support.finite _ x

end CrossedMatrices

/- # Bounds for the trace dual at small and large primes -/

namespace CrossedMatrices
open NumberField Finset
variable {E: Type} [Field E] [NumberField E]

def inertial (v: Place E) (g: Gal(E/ℚ)): Prop:=
  ∀ a: 𝓞 E,g • a - a ∈ v.asIdeal

end CrossedMatrices

/- # Residue fields and the finite exceptional set -/

namespace CrossedMatrices
open NumberField PrimeLift
variable {E: Type} [Field E] [NumberField E]

theorem place_residue (v: Place E) :
    ∃ (q: Nat.Primes) (f: 𝓞 E →+* Residue q),RingHom.ker f = v.asIdeal:=by
  let k:=(𝓞 E) ⧸ v.asIdeal
  let: Field k:=Ideal.Quotient.field _
  let: Finite k:=Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let q: Nat.Primes:=⟨ringChar k,CharP.char_is_prime k _⟩
  let: Fact q.val.Prime:=⟨q.property⟩
  let: CharP k q.val:=inferInstanceAs (CharP k (ringChar k))
  let: Algebra (ZMod q.val) k:=ZMod.algebra k q.val
  let e:=(IsAlgClosed.lift (R:=ZMod q.val): k →ₐ[ZMod q.val] Residue q).toRingHom
  refine ⟨q,e.comp (Ideal.Quotient.mk _),?_⟩
  ext a
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff e e.injective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem finite_primes (x: 𝓞 E) (hx: x ≠ 0) :
    {v: Place E | x ∈ v.asIdeal}.Finite:=by
  refine (local_finite (embed E x)⁻¹).subset ?_
  intro v hv h
  have hx0: embed E x ≠ 0:=(map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx
  have h1:=v.valuation_lt_one_iff_mem (K:=E) x |>.mpr hv
  have h2:=mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 ((local_iff _ _).mp h)
    zero_le zero_lt_one
  rw [← map_mul,mul_inv_cancel₀ hx0,map_one,one_mul] at h2
  exact lt_irrefl _ h2

def Unramified (v: Place E): Prop:=∀ g: Gal(E/ℚ),inertial v g → g = 1

theorem finite_ramified (E: Type) [Field E] [NumberField E] :
    {v: Place E | ¬ Unramified v}.Finite:=by
  have h (g: Gal(E/ℚ)) (hg: g ≠ 1) :
      {v: Place E | inertial v g}.Finite:=by
    have h' : ∃ x: 𝓞 E,g • x ≠ x:=by
      by_contra! hf
      apply hg
      have hh (x: 𝓞 E): g (embed E x) = embed E x:=congrArg (embed E) (hf x)
      ext x
      obtain ⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (𝓞 E) x
      rw [map_div₀,hh,hh]; rfl
    obtain ⟨x,hx⟩:=h'
    exact (finite_primes (g • x-x) (sub_ne_zero.mpr hx)).subset fun v hv => hv x
  refine ((Set.toFinite {g: Gal(E/ℚ) | g ≠ 1}).biUnion h).subset ?_
  intro v hv
  change ¬ ∀ g: Gal(E/ℚ),inertial v g → g = 1 at hv
  push Not at hv
  obtain ⟨g,hi,hg⟩:=hv
  exact Set.mem_iUnion₂.mpr ⟨g,hg,hi⟩

end CrossedMatrices

/- # A finite coset space on which a locally constant cocycle descends -/

namespace PrimeLift
open IntermediateField CrossedMatrices

variable {H: Subgroup Absolute}

theorem character_kernel (hH: IsOpen (H: Set Absolute))
    (u: H → Omega) (hu: IsLocallyConstant u) (hn: ∀ g,u g ≠ 0)
    (hm: ∀ g h,u (g*h) = u g * g.val (u h)) :
    ∃ (N: Subgroup H) (K: FieldPart),Finite (H ⧸ N) ∧
      (∀ h: H,h ∈ N ↔ u h = 1) ∧
      ∀ h: H,h ∈ N ↔ ∀ x: K,h.val x = x:=by
  have h1: u 1 = 1:=by
    have h:=hm 1 1
    rw [one_mul] at h
    exact mul_left_cancel₀ (hn 1) ((h.symm.trans (mul_one _).symm): u 1 * u 1 = u 1 * 1)
  let N: Subgroup H:={
    carrier:={g | u g = 1}
    one_mem' :=h1
    mul_mem' :=fun {a b} ha hb => by
      change u (a*b) = 1
      rw [hm,show u b = 1 from hb,map_one,mul_one]; exact ha
    inv_mem' :=fun {a} ha => by
      have h:=hm a⁻¹ a
      rw [inv_mul_cancel,h1,show u a = 1 from ha,map_one,mul_one] at h
      exact h.symm }
  have ho: IsOpen (N: Set H):=hu.isOpen_fiber 1
  let M:=N.map H.subtype
  have hM: IsOpen (M: Set Absolute):=hH.isOpenMap_subtype_val _ ho
  let C: ClosedSubgroup Absolute:=⟨M,M.isClosed_of_isOpen hM⟩
  let K:=fixedField M
  refine ⟨N,K,?_,fun _ => Iff.rfl,?_⟩
  · let: CompactSpace H:=isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
    let: Finite (Set.range u):=hu.range_finite.to_subtype
    let t: (H ⧸ N) → H:=Quotient.out
    let f (i: H ⧸ N): Set.range u:=⟨u (t i),Set.mem_range_self _⟩
    apply Finite.of_injective f
    intro i j h
    have he: u (t i) = u (t j):=congrArg Subtype.val h
    have hf: (t i)⁻¹ * t j ∈ N:=by
      change u _ = 1
      rw [hm,← he,← hm,inv_mul_cancel,h1]
    exact (QuotientGroup.out_eq' i).symm.trans ((QuotientGroup.eq.mpr hf).trans
      (QuotientGroup.out_eq' j))
  · intro h
    have he: K.fixingSubgroup = M:=InfiniteGalois.fixingSubgroup_fixedField C
    have hh: h ∈ N ↔ h.val ∈ M:=
      ⟨fun h' => ⟨h,h',rfl⟩,fun ⟨a,ha,hah⟩ => (H.subtype_injective hah: a = h) ▸ ha⟩
    rw [hh,← he,IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x => h _ x.property,fun h x hx => h ⟨x,hx⟩⟩

end PrimeLift

/- # A scalar Hilbert 90 argument for locally constant cocycles -/

namespace PrimeLift
open IntermediateField CrossedMatrices
variable {H: Subgroup Absolute}

theorem continuous_ninety (hH: IsOpen (H: Set Absolute))
    (u: H → Omega) (hu: IsLocallyConstant u) (hn: ∀ g,u g ≠ 0)
    (hm: ∀ g h,u (g*h) = u g * g.val (u h)) :
    ∃ x: Omega,x ≠ 0 ∧ ∀ g: H,u g * g.val x = x:=by
  classical
  obtain ⟨N,K,hf,hN,hK⟩:=character_kernel hH u hu hn hm
  let: Fintype (H ⧸ N):=Fintype.ofFinite _
  let t: H ⧸ N → H:=Quotient.out
  have ht (i: H ⧸ N): (↑(t i): H ⧸ N) = i:=QuotientGroup.out_eq' _
  let f (i: H ⧸ N): K →* Omega:=
    (t i).val.toAlgHom.toMonoidHom.comp (algebraMap K Omega).toMonoidHom
  have hi: Function.Injective f:=by
    intro i j he
    have h: (t i)⁻¹ * t j ∈ N:=by
      rw [hK]
      intro x
      change (t i).val.symm ((t j).val x) = _
      rw [← show (t i).val x = (t j).val x from DFunLike.congr_fun he x]
      exact AlgEquiv.symm_apply_apply _ _
    exact (ht i).symm.trans ((QuotientGroup.eq.mpr h).trans (ht j))
  have he: ∃ a: K,∑ i,f i a • u (t i) ≠ 0:=by
    by_contra! h
    exact hn (t (↑(1:H): H ⧸ N))
      (separate_one (⊥ : Submodule Omega Omega) f hi (fun i => u (t i)) h (↑(1:H): H ⧸ N))
  obtain ⟨a,ha⟩:=he
  refine ⟨_,ha,fun g => ?_⟩
  simp only [smul_eq_mul,map_sum,Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun i => ?_)
  let h:=(t (g • i))⁻¹ * (g*t i)
  have hh: h ∈ N:=by
    apply QuotientGroup.eq.mp
    change (↑(t (g • i)): H ⧸ N) = g • (↑(t i): H ⧸ N)
    rw [ht,ht]
  have h1: u (t (g • i)) = u (g*t i):=by
    rw [show g*t i = t (g • i) * h by unfold h; group,hm,(hN _).mp hh,map_one,mul_one]
  have h2: (t (g • i)).val a = (g*t i).val a:=by
    rw [show g*t i = t (g • i) * h by unfold h; group]
    change _ = (t (g • i)).val (h.val a)
    rw [(hK h).mp hh a]
  change u g * g.val ((t i).val a * u (t i)) = (t (g • i)).val a * u (t (g • i))
  rw [h1,h2,hm,map_mul]
  change _ = g.val ((t i).val a) * _
  ring

end PrimeLift

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8454bdd54eb083edd07c94bd8ae70cd02144513f/proofs/OeisA217785.conjecture_4.R1.H1.R1.H2.lean#L4-L1098 (via LTS Wiki)

namespace SunPrimeIdeal
open IsDedekindDomain NumberField Filter
open scoped nonZeroDivisors Topology

variable (K: Type) [Field K] [NumberField K]

private abbrev Ideals:=(Ideal (𝓞 K))⁰
private abbrev Places:=HeightOneSpectrum (𝓞 K)

private lemma norm_pos (I: Ideals K): 0 < I.val.absNorm:=
  Nat.pos_of_ne_zero (fun h => (nonZeroDivisors.ne_zero I.prop) (Ideal.absNorm_eq_zero_iff.mp h))

theorem not_summable_ideals: ¬ Summable (fun I: Ideals K => (I.val.absNorm: ℝ)⁻¹):=by
  classical
  intro hs
  let f (n: ℕ) (I: Ideals K): ℝ:=if I.val.absNorm ≤ n then (n: ℝ)⁻¹ else 0
  have ht: Tendsto (fun n: ℕ => ∑' I,f n I) atTop (𝓝 0):=by
    have ht:=tendsto_tsum_of_dominated_convergence (𝓕:=atTop) (g:=fun _: Ideals K => (0: ℝ))
      (f:=f) hs (fun I => ?_) (Eventually.of_forall fun n I => ?_)
    · simpa using ht
    · apply Tendsto.congr' _ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop I.val.absNorm] with n hn
      simp [f,hn]
    · dsimp [f]
      split
      next h => simpa using inv_anti₀ (by exact_mod_cast norm_pos K I) (by exact_mod_cast h)
      next => simp
  have he (n: ℕ) :
      (∑' I,f n I) = (Nat.card {I: Ideals K // I.val.absNorm ≤ (n: ℝ)}: ℝ) / n:=by
    let T:=(Ideal.finite_setOfPred_absNorm_le₀ (S:=𝓞 K) n).toFinset
    rw [tsum_eq_sum (s:=T) (fun I hI => ?_)]
    · have he: (∑ I ∈ T,f n I) = T.card * (n: ℝ)⁻¹:=by
        rw [← nsmul_eq_mul,← Finset.sum_const]
        exact Finset.sum_congr rfl fun I hI => if_pos (by simpa [T] using hI)
      rw [he,div_eq_mul_inv]
      congr 2
      simp only [Nat.cast_le]
      exact (Set.ncard_eq_toFinset_card _ _).symm
    · exact if_neg (by simpa [T] using hI)
  have hlim:=(NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  have heq:=tendsto_nhds_unique ht (hlim.congr fun n => (he n).symm)
  exact (dedekindZeta_residue_ne_zero K) heq.symm

lemma prime_norm_gt_one (P: Places K): 1 < P.asIdeal.absNorm:=by
  have h0:=(Ideal.absNorm_eq_zero_iff (I:=P.asIdeal)).not.mpr P.ne_bot
  have h1:=(Ideal.absNorm_eq_one_iff (I:=P.asIdeal)).not.mpr P.isPrime.ne_top
  omega

lemma encode (I: Ideals K): ∃ S: Finset (Places K × ℕ),
    ∏ z ∈ S,z.1.asIdeal^(z.2+1) = I.val:=by
  classical
  let m:=UniqueFactorizationMonoid.normalizedFactors I.val
  let D:=m.toFinset
  have hm (P: D): Prime P.val:=
    UniqueFactorizationMonoid.prime_of_normalized_factor _ (Multiset.mem_toFinset.mp P.prop)
  let c (P: D): Places K × ℕ:=
    (⟨P.val,Ideal.isPrime_of_prime (hm P),(hm P).ne_zero⟩,m.count P.val - 1)
  refine ⟨D.attach.image c,?_⟩
  rw [Finset.prod_image (by intro P _ Q _ he; exact Subtype.ext (congrArg (fun z: Places K × ℕ => z.1.asIdeal) he))]
  have he (P: D): (c P).1.asIdeal^((c P).2+1) = P.val^(m.count P.val):=by
    change P.val^(m.count P.val - 1 + 1) = _
    rw [Nat.sub_add_cancel (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp P.prop))]
  simp_rw [he,Finset.prod_attach D (fun P => P ^ m.count P)]
  rw [← Finset.prod_multiset_count]
  exact Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.ne_zero I.prop)

lemma power_summability {ι: Type*} (w: ι → ℝ) (hw: ∀ i,0 ≤ w i)
    (hhalf: ∀ i,w i ≤ 1/2) (hs: Summable w) :
    Summable (fun z: ι × ℕ => w z.1 ^ (z.2+1)):=by
  have hgeo (i: ι): HasSum (fun j: ℕ => w i ^ j) (1-w i)⁻¹:=
    hasSum_geometric_of_lt_one (hw i) (lt_of_le_of_lt (hhalf i) (by norm_num))
  apply (summable_prod_of_nonneg (fun z => pow_nonneg (hw z.1) _)).mpr
  constructor
  · intro i
    simpa only [pow_succ] using (hgeo i).summable.mul_right (w i)
  · apply (hs.mul_left 2).of_nonneg_of_le (fun i => tsum_nonneg (fun j => pow_nonneg (hw i) _))
    intro i
    change (∑' j: ℕ,w i ^ (j+1)) ≤ 2 * w i
    simp only [pow_succ,((hgeo i).mul_right (w i)).tsum_eq]
    have hh: (1-w i)⁻¹ ≤ 2:=by
      have h: (1/2: ℝ) ≤ 1-w i:=by linarith [hhalf i]
      simpa using inv_anti₀ (by norm_num: (0:ℝ) < 1/2) h
    exact mul_le_mul_of_nonneg_right hh (hw i)

theorem not_summable_primes: ¬ Summable (fun P: Places K => (P.asIdeal.absNorm: ℝ)⁻¹):=by
  classical
  intro hs
  let w (P: Places K):=(P.asIdeal.absNorm: ℝ)⁻¹
  let v (z: Places K × ℕ):=w z.1 ^ (z.2+1)
  have hw (P): 0 ≤ w P:=by dsimp [w]; positivity
  have hhalf (P): w P ≤ 1/2:=by
    have h: (2: ℝ) ≤ P.asIdeal.absNorm:=by exact_mod_cast (show 2 ≤ P.asIdeal.absNorm from prime_norm_gt_one K P)
    dsimp [w]; rw [one_div]; exact inv_anti₀ (by norm_num) h
  have hv: Summable v:=power_summability w hw hhalf hs
  choose code hcode using encode K
  have hinj: Function.Injective code:=fun I J he => Subtype.ext
    ((hcode I).symm.trans ((congrArg (fun S: Finset (Places K × ℕ) => ∏ z ∈ S,z.1.asIdeal^(z.2+1)) he).trans (hcode J)))
  have hprod: Summable (fun S: Finset (Places K × ℕ) => ∏ z ∈ S,v z):=
    summable_finsetProd_of_summable_nonneg (fun z => pow_nonneg (hw z.1) _) hv
  apply not_summable_ideals K
  apply (hprod.comp_injective hinj).congr
  intro I
  change (∏ z ∈ code I,w z.1 ^ (z.2+1)) = _
  rw [← hcode I,map_prod]
  simp [w,map_pow,Finset.prod_inv_distrib,inv_pow]

end SunPrimeIdeal

namespace SunDegreeOne
open NumberField
private noncomputable def rationalPrime {K: Type} [Field K] [NumberField K] (P: Ideal (𝓞 K)):=
  (P.under ℤ).absNorm

private theorem square_le_norm {K: Type} [Field K] [NumberField K] (P: Ideal (𝓞 K))
    [P.IsMaximal] (hn: ¬ P.absNorm.Prime) :
    (rationalPrime P).Prime ∧ (rationalPrime P)^2 ≤ P.absNorm:=by
  let q:=rationalPrime P
  let: NeZero P:=⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have hq: q.Prime:=Nat.absNorm_under_prime P
  let: P.LiesOver (Ideal.span {(q: ℤ)}):=Int.liesOver_span_absNorm P
  have he: q^(P.inertiaDeg ℤ) = P.absNorm:=Ideal.pow_inertiaDeg q P
  have hepos:=Ideal.inertiaDeg_pos P ℤ
  have htwo: 2 ≤ P.inertiaDeg ℤ:=by
    by_contra! h
    have h1: P.inertiaDeg ℤ = 1:=by omega
    exact hn (by simpa [← he,h1] using hq)
  exact ⟨hq,he ▸ Nat.pow_le_pow_right hq.pos htwo⟩

private theorem fiber_bound {K: Type} [Field K] [NumberField K] (T: Finset (Ideal (𝓞 K)))
    (hT: ∀ P ∈ T,P.IsMaximal) (q: ℕ) (hq: q.Prime) :
    (T.filter (fun P => rationalPrime P = q)).card ≤ Module.finrank ℚ K:=by
  classical
  let B: Ideal ℤ:=Ideal.span {(q: ℤ)}
  let: Fact q.Prime:=⟨hq⟩
  have hB: B ≠ ⊥ :=by simpa [B] using hq.ne_zero
  apply le_trans (Finset.card_le_card (t:=IsDedekindDomain.primesOverFinset B (𝓞 K)) ?_)
  · rw [← NumberField.RingOfIntegers.rank,← Ideal.sum_ramification_inertia_eq_finrank B (𝓞 K)]
    have hc: (IsDedekindDomain.primesOverFinset B (𝓞 K)).card = Fintype.card (B.primesOver (𝓞 K)):=by
      rw [← Set.ncard_coe_finset,IsDedekindDomain.coe_primesOverFinset hB,Set.fintypeCard_eq_ncard]
    rw [hc,← Finset.card_univ,Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun P _ => Nat.mul_pos (Ideal.ramificationIdx_pos P.val ℤ) (Ideal.inertiaDeg_pos P.val ℤ)
  · intro P hP
    obtain ⟨ht,he⟩:=Finset.mem_filter.mp hP
    let: P.IsMaximal:=hT P ht
    apply (IsDedekindDomain.mem_primesOverFinset_iff hB _).mpr
    refine ⟨inferInstance,?_⟩
    change P.LiesOver (Ideal.span {(q: ℤ)})
    rw [← he]
    exact Int.liesOver_span_absNorm P

private theorem summable_of_majorant (K: Type) [Field K] [NumberField K]
    (w: Ideal (𝓞 K) → ℝ) (v: ℕ → ℝ) (hw: ∀ P,0 ≤ w P)
    (hv: ∀ q,0 ≤ v q) (hs: Summable v)
    (major: ∀ (P: Ideal (𝓞 K)) [P.IsMaximal],w P ≤ v (rationalPrime P)) :
    Summable (fun P: IsDedekindDomain.HeightOneSpectrum (𝓞 K) => w P.asIdeal):=by
  classical
  let D: ℝ:=Module.finrank ℚ K
  apply summable_of_sum_le (c:=D * ∑' q,v q) (fun P: IsDedekindDomain.HeightOneSpectrum (𝓞 K) => hw P.asIdeal)
  intro U
  let T:=U.image IsDedekindDomain.HeightOneSpectrum.asIdeal
  have hT (P) (hP: P ∈ T): P.IsMaximal:=by
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hP
    infer_instance
  have him: ∑ P ∈ U,w P.asIdeal = ∑ P ∈ T,w P:=by
    rw [Finset.sum_image IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn]
  change ∑ P ∈ U,w P.asIdeal ≤ _
  rw [him]
  let qs:=T.image rationalPrime
  calc
    ∑ P ∈ T,w P = ∑ q ∈ qs,∑ P ∈ T with rationalPrime P = q,w P:=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem rationalPrime) w).symm
    _ ≤ ∑ q ∈ qs,D * v q:=by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hq
      let: P.IsMaximal:=hT P hP
      let: NeZero P:=⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
      let q:=rationalPrime P
      let F:=T.filter (fun J => rationalPrime J = q)
      calc
        ∑ J ∈ F,w J ≤ ∑ _J ∈ F,v q:=by
          apply Finset.sum_le_sum
          intro J hJ
          obtain ⟨hj,he⟩:=Finset.mem_filter.mp hJ
          let: J.IsMaximal:=hT J hj
          exact he ▸ major J
        _ = (F.card: ℝ) * v q:=by simp
        _ ≤ D * v q:=by
          apply mul_le_mul_of_nonneg_right _ (hv q)
          dsimp only [D,F]
          exact_mod_cast fiber_bound T hT q (Nat.absNorm_under_prime P)
    _ = D * ∑ q ∈ qs,v q:=(Finset.mul_sum ..).symm
    _ ≤ D * ∑' q,v q:=by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      exact hs.sum_le_tsum qs (fun q _ => hv q)

/-- Absolute convergence of the prime ideal series to the right of one. -/
theorem summable_norm_rpow (K: Type) [Field K] [NumberField K] {s: ℝ} (hs: 1 < s) :
    Summable (fun P: IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (P.asIdeal.absNorm: ℝ)^(-s)):=by
  apply summable_of_majorant K (fun P => (P.absNorm: ℝ)^(-s)) (fun q => (q: ℝ)^(-s))
    (by intro P; positivity) (by intro q; positivity) (Real.summable_nat_rpow.mpr (by linarith))
  intro P hP
  let q:=rationalPrime P
  let: NeZero P:=⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have hq: q.Prime:=Nat.absNorm_under_prime P
  let: P.LiesOver (Ideal.span {(q: ℤ)}):=Int.liesOver_span_absNorm P
  have he:=Ideal.pow_inertiaDeg q P
  have hd: q ∣ P.absNorm:=he ▸ dvd_pow_self q (Ideal.inertiaDeg_pos P ℤ).ne'
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hq.pos) _ (by linarith)
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne P))) hd

/-- Composite prime-ideal norms have a uniformly bounded reciprocal sum. -/
theorem composite_bound: ∀ (K: Type) [Field K] [NumberField K],∃ C: ℝ,
    ∀ T: Finset (Ideal (𝓞 K)),(∀ P ∈ T,P.IsMaximal ∧ ¬ P.absNorm.Prime) →
      ∑ P ∈ T,(P.absNorm: ℝ)⁻¹ ≤ C:=by
  intro K _ _
  classical
  let D: ℝ:=Module.finrank ℚ K
  let v (n: ℕ):=((n: ℝ)^2)⁻¹
  have hs: Summable v:=Real.summable_nat_pow_inv.mpr (by decide)
  refine ⟨D * ∑' n,v n,fun T hT => ?_⟩
  let w (P: Ideal (𝓞 K)):=(P.absNorm: ℝ)⁻¹
  let qs:=T.image rationalPrime
  have hi (P) (hP: P ∈ T): (rationalPrime P).Prime ∧ (rationalPrime P)^2 ≤ P.absNorm:=by
    let: P.IsMaximal:=(hT P hP).1
    exact square_le_norm P (hT P hP).2
  calc
    ∑ P ∈ T,w P = ∑ q ∈ qs,∑ P ∈ T with rationalPrime P = q,w P:=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem rationalPrime) w).symm
    _ ≤ ∑ q ∈ qs,D * v q:=by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hq
      let q:=rationalPrime P
      have hqp: q.Prime:=(hi P hP).1
      let F:=T.filter (fun J => rationalPrime J = q)
      calc
        ∑ J ∈ F,w J ≤ ∑ _J ∈ F,v q:=by
          apply Finset.sum_le_sum
          intro J hJ
          obtain ⟨hj,he⟩:=Finset.mem_filter.mp hJ
          have hle: q^2 ≤ J.absNorm:=he ▸ (hi J hj).2
          apply inv_anti₀ (by exact_mod_cast pow_pos hqp.pos 2)
          exact_mod_cast hle
        _ = (F.card: ℝ) * v q:=by simp
        _ ≤ D * v q:=by
          apply mul_le_mul_of_nonneg_right _ (by dsimp [v]; positivity)
          dsimp only [D,F]
          exact_mod_cast fiber_bound T (fun J h => (hT J h).1) q hqp
    _ = D * ∑ q ∈ qs,v q:=(Finset.mul_sum ..).symm
    _ ≤ D * ∑' n,v n:=by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      exact hs.sum_le_tsum qs (fun _ _ => by dsimp [v]; positivity)

end SunDegreeOne

namespace SunIdealZeta
open IsDedekindDomain NumberField Filter
open scoped nonZeroDivisors Topology
variable (K: Type) [Field K] [NumberField K]
private abbrev Ideals:=(Ideal (𝓞 K))⁰
private abbrev Places:=HeightOneSpectrum (𝓞 K)

noncomputable def idealSum (s: ℝ):=∑' I: Ideals K,(I.val.absNorm: ℝ)^(-s)
noncomputable def primeSum (s: ℝ):=∑' P: Places K,(P.asIdeal.absNorm: ℝ)^(-s)

open SunPrimeIdeal (prime_norm_gt_one encode power_summability)

private lemma half_bound {s: ℝ} (hs: 1 ≤ s) (P: Places K): (P.asIdeal.absNorm: ℝ)^(-s) ≤ 1/2:=by
  have hn: (2: ℝ) ≤ P.asIdeal.absNorm:=by exact_mod_cast prime_norm_gt_one K P
  calc
    _ ≤ (P.asIdeal.absNorm: ℝ)^(-(1: ℝ)):=Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
    _ ≤ 1/2:=by rw [Real.rpow_neg_one,one_div]; exact inv_anti₀ (by norm_num) hn

private lemma factor_weights (S: Finset (Places K × ℕ)) (s: ℝ) :
    (∏ z ∈ S,((z.1.asIdeal.absNorm: ℝ)^(-s))^(z.2+1)) =
    (((∏ z ∈ S,z.1.asIdeal^(z.2+1)).absNorm: ℕ): ℝ)^(-s):=by
  rw [map_prod,Nat.cast_prod,← Real.finsetProd_rpow _ _ (by intros; positivity)]
  apply Finset.prod_congr rfl
  intro z _
  rw [map_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul_natCast (by positivity)]
  rw [mul_comm]

private lemma sum_finset_products_le {ι: Type} (v: ι → ℝ) (hv: ∀ i,0 ≤ v i) (h: Summable v) :
    (∑' S: Finset ι,∏ z ∈ S,v z) ≤ Real.exp (∑' z,v z):=by
  classical
  apply Real.tsum_le_of_sum_le (fun S => Finset.prod_nonneg (fun i _ => hv i))
  intro T
  calc
    _ ≤ ∑ S ∈ (T.biUnion id).powerset,∏ z ∈ S,v z:=
      Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => Finset.mem_powerset.mpr
        (Finset.subset_biUnion_of_mem id hS)) (fun S _ _ => Finset.prod_nonneg fun i _ => hv i)
    _ = ∏ i ∈ T.biUnion id,(1 + v i):=(Finset.prod_one_add _).symm
    _ ≤ _:=(Real.prod_one_add_le_exp_sum _ hv).trans
      (Real.exp_le_exp.mpr (h.sum_le_tsum _ (fun i _ => hv i)))

private lemma ideal_majorant {s: ℝ} (hs: 1 < s) :
    Summable (fun I: Ideals K => (I.val.absNorm: ℝ)^(-s)) ∧
    idealSum K s ≤ Real.exp (∑' z: Places K × ℕ,((z.1.asIdeal.absNorm: ℝ)^(-s))^(z.2+1)):=by
  let w (P: Places K):=(P.asIdeal.absNorm: ℝ)^(-s)
  let v (z: Places K × ℕ):=w z.1 ^ (z.2+1)
  have hw (P): 0 ≤ w P:=by dsimp [w]; positivity
  have hv (z): 0 ≤ v z:=pow_nonneg (hw _) _
  have hs' :=power_summability w hw (half_bound K hs.le) (SunDegreeOne.summable_norm_rpow K hs)
  have hf:=summable_finsetProd_of_summable_nonneg hv hs'
  choose code hcode using encode K
  have hi: Function.Injective code:=fun I J he => Subtype.ext
    ((hcode I).symm.trans ((congrArg (fun S: Finset (Places K × ℕ) => ∏ z ∈ S,z.1.asIdeal^(z.2+1)) he).trans (hcode J)))
  have he (I): (∏ z ∈ code I,v z) = (I.val.absNorm: ℝ)^(-s):=by
    rw [← hcode I]; exact factor_weights K _ s
  have ha:=(hf.comp_injective hi).congr he
  refine ⟨ha,le_trans ?_ (sum_finset_products_le v hv hs')⟩
  exact Summable.tsum_le_tsum_of_inj (g:=fun S: Finset (Places K × ℕ) => ∏ i ∈ S,v i) code hi
    (fun S _ => Finset.prod_nonneg fun i _ => hv i) (fun I => (he I).ge) ha hf

private noncomputable def squarefreeIdeal (S: Finset (Places K)): Ideals K:=
  ⟨∏ P ∈ S,P.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun P _ => P.ne_bot)⟩

private lemma squarefree_injective: Function.Injective (squarefreeIdeal K):=by
  have hd (S: Finset (Places K)) (P: Places K): P.asIdeal ∣ (squarefreeIdeal K S).val ↔ P ∈ S:=by
    constructor
    · intro h
      obtain ⟨Q,hQ,hd⟩:=(P.prime.dvd_finsetProd_iff _).mp h
      have he:=P.prime.associated_of_dvd Q.prime hd
      rw [associated_eq_eq] at he
      exact (HeightOneSpectrum.asIdeal_injective he) ▸ hQ
    · exact Finset.dvd_prod_of_mem _
  intro S T he
  ext P
  rw [← hd,← hd,he]

private lemma squarefree_bound {s: ℝ} (hs: 1 < s) (T: Finset (Places K)) :
    ∏ P ∈ T,(1 + (P.asIdeal.absNorm: ℝ)^(-s)) ≤ idealSum K s:=by
  classical
  rw [Finset.prod_one_add]
  let w (I: Ideals K):=(I.val.absNorm: ℝ)^(-s)
  have hw (S: Finset (Places K)) :
      (∏ P ∈ S,(P.asIdeal.absNorm: ℝ)^(-s)) = w (squarefreeIdeal K S):=by
    dsimp [w,squarefreeIdeal]
    rw [map_prod,Nat.cast_prod]
    exact Real.finsetProd_rpow _ _ (by intros; positivity) _
  simp_rw [hw]
  rw [← Finset.sum_image (squarefree_injective K).injOn]
  exact (ideal_majorant K hs).1.sum_le_tsum _ (by intros; dsimp [w]; positivity)

private lemma square_bound {s: ℝ} (hs: 1 ≤ s) (P: Places K) :
    ((P.asIdeal.absNorm: ℝ)^(-s))^2 ≤ (P.asIdeal.absNorm: ℝ)^(-(2:ℝ)):=by
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (prime_norm_gt_one K P).le
  · push_cast; linarith

private lemma ideal_pos {s: ℝ} (hs: 1 < s): 0 < idealSum K s:=
  lt_of_lt_of_le (by norm_num: (0:ℝ) < 1) (by simpa using squarefree_bound K hs ∅)

/-- The squarefree ideals supply the lower Euler-product estimate. -/
theorem primeSum_le_log_add {s: ℝ} (hs: 1 < s) :
    primeSum K s ≤ Real.log (idealSum K s) + primeSum K 2:=by
  apply (SunDegreeOne.summable_norm_rpow K hs).tsum_le_of_sum_le
  intro T
  let w (P: Places K):=(P.asIdeal.absNorm: ℝ)^(-s)
  have hw (P): 0 ≤ w P:=by dsimp [w]; positivity
  have ht (P): w P ≤ Real.log (1+w P) + (P.asIdeal.absNorm: ℝ)^(-(2:ℝ)):=by
    have hl:=Real.le_log_one_add_of_nonneg (hw P)
    have hq: w P - (w P)^2 ≤ 2*w P/(w P+2):=by
      apply (le_div_iff₀ (by linarith [hw P])).mpr
      nlinarith [sq_nonneg (w P),pow_nonneg (hw P) 3]
    linarith [square_bound K hs.le P]
  have hlog:=Real.log_le_log (Finset.prod_pos (f:=fun P => 1 + w P) (fun P _ => by linarith [hw P]))
    (squarefree_bound K hs T)
  rw [Real.log_prod (fun P _ => by linarith [hw P])] at hlog
  have hsum:=Finset.sum_le_sum (s:=T) (fun P _ => ht P)
  rw [Finset.sum_add_distrib] at hsum
  have hsq:=(SunDegreeOne.summable_norm_rpow K (by norm_num: (1:ℝ) < 2)).sum_le_tsum T (by intros; positivity)
  exact hsum.trans (add_le_add hlog hsq)

/-- Higher powers of prime ideals give a uniformly bounded contribution. -/
theorem log_le_primeSum_add {s: ℝ} (hs: 1 < s) :
    Real.log (idealSum K s) ≤ primeSum K s + 2 * primeSum K 2:=by
  let w (P: Places K):=(P.asIdeal.absNorm: ℝ)^(-s)
  have hw (P): 0 ≤ w P:=by dsimp [w]; positivity
  have half:=half_bound K hs.le
  have hpower:=power_summability w hw half (SunDegreeOne.summable_norm_rpow K hs)
  have hh:=Real.log_le_log (ideal_pos K hs) (ideal_majorant K hs).2
  rw [Real.log_exp,hpower.tsum_prod] at hh
  apply hh.trans
  have hsq:=SunDegreeOne.summable_norm_rpow K (by norm_num: (1:ℝ) < 2)
  have hmajor:=(SunDegreeOne.summable_norm_rpow K hs).add (hsq.mul_left 2)
  change _ ≤ (∑' P,w P) + 2 * (∑' P: Places K,(P.asIdeal.absNorm: ℝ)^(-(2:ℝ)))
  rw [← tsum_mul_left,← Summable.tsum_add (SunDegreeOne.summable_norm_rpow K hs) (hsq.mul_left 2)]
  apply hpower.prod.tsum_le_tsum _ hmajor
  intro P
  have hp: w P ≤ 1/2:=half P
  have hgeo:=(hasSum_geometric_of_lt_one (hw P) (lt_of_le_of_lt hp (by norm_num: (1:ℝ)/2 < 1))).mul_right (w P)
  change (∑' n: ℕ,w P ^ (n+1)) ≤ _
  simp only [pow_succ,hgeo.tsum_eq]
  have hadd: (1-w P)⁻¹*w P ≤ w P + 2*(w P)^2:=by
    rw [← div_eq_inv_mul,div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (w P)) (show 0 ≤ 1-2*w P by linarith)]
  exact hadd.trans (by gcongr; exact square_bound K hs.le P)

theorem ofReal_idealSum {s: ℝ} (hs: 1 < s) :
    (idealSum K s: ℂ) = NumberField.dedekindZeta K s:=by
  classical
  let ν (I: Ideals K):=I.val.absNorm
  let w (I: Ideals K):=(ν I: ℝ)^(-s)
  have hgroup:=((ideal_majorant K hs).1.hasSum.tsum_fiberwise ν).tsum_eq
  change (∑' n,∑' I: ν ⁻¹' {n},w I.val) = idealSum K s at hgroup
  rw [← hgroup,Complex.ofReal_tsum]
  unfold NumberField.dedekindZeta LSeries
  apply tsum_congr
  intro n
  by_cases hn: n = 0
  · subst n
    have: IsEmpty (ν ⁻¹' {0}):=⟨fun I =>
      (nonZeroDivisors.ne_zero I.val.prop) (Ideal.absNorm_eq_zero_iff.mp I.prop)⟩
    simp
  · let e: (ν ⁻¹' {n}) ≃ {P: Ideal (𝓞 K) // P.absNorm = n}:=
      { toFun:=fun I => ⟨I.val.val,I.prop⟩
        invFun:=fun P => ⟨⟨P.val,mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
          hn (P.prop ▸ (by rw [h,map_zero]: P.val.absNorm = 0)))⟩,P.prop⟩
        left_inv:=fun _ => rfl
        right_inv:=fun _ => rfl }
    have he (I: ν ⁻¹' {n}): w I.val = (n: ℝ)^(-s):=by
      change (ν I.val: ℝ)^(-s) = _
      rw [show ν I.val = n from I.prop]
    simp_rw [he]
    rw [tsum_const,nsmul_eq_mul,Nat.card_congr e,LSeries.term_of_ne_zero hn,
      Real.rpow_neg (Nat.cast_nonneg _),Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg _),div_eq_mul_inv]
    push_cast
    rfl

theorem tendsto_log_idealSum_add_log :
    Tendsto (fun s: ℝ => Real.log (idealSum K s) + Real.log (s-1)) (𝓝[>] 1)
      (𝓝 (Real.log (NumberField.dedekindZeta_residue K))):=by
  have hc:=Complex.continuous_re.continuousAt.tendsto.comp
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have ha: Tendsto (fun s: ℝ => (s-1)*idealSum K s) (𝓝[>] 1)
      (𝓝 (NumberField.dedekindZeta_residue K)):=by
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change ((s-1: ℂ) * NumberField.dedekindZeta K s).re = _
    rw [← ofReal_idealSum K hs]
    simp
  apply (ha.log (NumberField.dedekindZeta_residue_ne_zero K)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.log_mul (sub_pos.mpr hs).ne' (ideal_pos K hs).ne',add_comm]

theorem bounded_primeSum_add_log :
    ∃ C: ℝ,∀ᶠ s: ℝ in 𝓝[>] 1,|primeSum K s + Real.log (s-1)| ≤ C:=by
  let r:=Real.log (NumberField.dedekindZeta_residue K)
  have hl:=tendsto_log_idealSum_add_log K
  have hu:=hl.eventually_lt_const (show Real.log (NumberField.dedekindZeta_residue K) < r+1 by dsimp [r]; linarith)
  have hd:=hl.eventually_const_lt (show r-1 < Real.log (NumberField.dedekindZeta_residue K) by dsimp [r]; linarith)
  refine ⟨|r|+1+2*primeSum K 2,?_⟩
  filter_upwards [hu,hd,self_mem_nhdsWithin] with s hu hd hs
  apply abs_le.mpr
  have h₁:=primeSum_le_log_add K hs
  have h₂:=log_le_primeSum_add K hs
  have hp: 0 ≤ primeSum K 2:=tsum_nonneg (by intro P; positivity)
  exact ⟨by linarith [neg_abs_le r],by linarith [le_abs_self r]⟩

end SunIdealZeta

namespace SunPrimeDensity
open NumberField IsDedekindDomain Filter Set
open scoped Topology
variable (K: Type) [Field K] [NumberField K]
private abbrev Places:=HeightOneSpectrum (𝓞 K)
private theorem norm_pos (P: Places K): 0 < (P.asIdeal.absNorm: ℝ):=by
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)

/-- The prime ideal zeta sum tends to infinity as its exponent approaches one
from above. -/
theorem tendsto_primeIdealZetaSum_atTop :
    Tendsto (fun s => (univ: Set (Places K)).primeIdealZetaSum s) (𝓝[>] 1) atTop:=by
  classical
  apply tendsto_atTop.2
  intro C
  have hex: ∃ T: Finset (Places K),C < ∑ P ∈ T,(P.asIdeal.absNorm: ℝ)⁻¹:=by
    by_contra! h
    exact SunPrimeIdeal.not_summable_primes K (summable_of_sum_le (by intro P; positivity) h)
  obtain ⟨T,hT⟩:=hex
  have hlim: Tendsto (fun s: ℝ => ∑ P ∈ T,(P.asIdeal.absNorm: ℝ)^(-s))
      (𝓝[>] 1) (𝓝 (∑ P ∈ T,(P.asIdeal.absNorm: ℝ)⁻¹)):=by
    apply tendsto_finsetSum
    intro P _
    have h:=((Real.continuousAt_const_rpow (norm_pos K P).ne').comp (continuous_neg.continuousAt (x:=(1: ℝ)))).tendsto
    simpa only [Function.comp_def,Real.rpow_neg_one] using h.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (lt_mem_nhds hT),self_mem_nhdsWithin] with s h hs
  rw [Set.primeIdealZetaSum_def,tsum_univ (fun P: Places K => (P.asIdeal.absNorm: ℝ)^(-s))]
  exact h.le.trans ((SunDegreeOne.summable_norm_rpow K hs).sum_le_tsum T (by intros; positivity))

/-- Positive Dirichlet density forces divergence of the reciprocal norm sum. -/
theorem not_summable_of_pos_density (S: Set (Places K)) {δ: ℝ}
    (hδ: 0 < δ) (hS: S.HasDirichletDensity δ) :
    ¬ Summable (fun P: S => (P.val.asIdeal.absNorm: ℝ)⁻¹):=by
  intro h
  have hc: ∀ᶠ s in 𝓝[>] (1: ℝ),S.primeIdealZetaSum s ≤ ∑' P: S,(P.val.asIdeal.absNorm: ℝ)⁻¹:=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hle (P: S): (P.val.asIdeal.absNorm: ℝ)^(-s) ≤ (P.val.asIdeal.absNorm: ℝ)⁻¹:=by
      rw [← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.val.ne_bot))
      · exact neg_le_neg (le_of_lt hs)
    exact ((SunDegreeOne.summable_norm_rpow K hs).subtype S).tsum_le_tsum hle h
  have ht:=(tendsto_primeIdealZetaSum_atTop K).atTop_mul_pos hδ hS
  have hden:=(tendsto_primeIdealZetaSum_atTop K).eventually_gt_atTop 0
  have hc' : Tendsto S.primeIdealZetaSum (𝓝[>] 1) atTop:=by
    apply ht.congr'
    filter_upwards [hden] with s hs
    exact mul_div_cancel₀ _ hs.ne'
  obtain ⟨_,hbig,hsmall⟩:=(hc'.eventually_gt_atTop (∑' P: S,(P.val.asIdeal.absNorm: ℝ)⁻¹) |>.and hc).exists
  exact hbig.not_ge hsmall

end SunPrimeDensity

namespace SunRelativeDensity
open NumberField IsDedekindDomain Filter Set
open scoped Topology
variable (K L: Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private abbrev Places (F: Type) [Field F] [NumberField F]:=HeightOneSpectrum (𝓞 F)
private abbrev below (P: Places L):=P.under (𝓞 K)
def splitPrimes: Set (Places K):={q | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧
    q.asIdeal.inertiaDegIn (𝓞 L) = 1}

omit [IsGalois K L] in
private lemma lies_of_below (P: Places L) (q: Places K) (h: below K L P = q) :
    P.asIdeal.LiesOver q.asIdeal:=h ▸ (inferInstance: P.asIdeal.LiesOver (P.asIdeal.under (𝓞 K)))

private noncomputable def fibreEquiv (q: Places K) :
    ((below K L) ⁻¹' {q}) ≃ q.asIdeal.primesOver (𝓞 L) where
  toFun P:=⟨P.val.asIdeal,P.val.isPrime,lies_of_below K L P.val q P.prop⟩
  invFun Q:=⟨⟨Q.val,Q.prop.1,Ideal.ne_bot_of_mem_primesOver q.ne_bot Q.prop⟩,by
    let: Q.val.LiesOver q.asIdeal:=Q.prop.2
    exact HeightOneSpectrum.ext (Q.val.over_def q.asIdeal).symm⟩
  left_inv _:=rfl
  right_inv _:=rfl

private noncomputable def fibreSum (q: Places K) (s: ℝ): ℝ:=
  ∑' P: (below K L) ⁻¹' {q},(P.val.asIdeal.absNorm: ℝ)^(-s)

private lemma fibre_eq (q: Places K) (s: ℝ) :
    fibreSum K L q s = (q.asIdeal.primesOver (𝓞 L)).ncard *
      (((q.asIdeal.absNorm^(q.asIdeal.inertiaDegIn (𝓞 L)): ℕ): ℝ)^(-s)):=by
  have hnorm (P: (below K L) ⁻¹' {q}) :
      P.val.asIdeal.absNorm = q.asIdeal.absNorm^(q.asIdeal.inertiaDegIn (𝓞 L)):=by
    let: P.val.asIdeal.LiesOver q.asIdeal:=lies_of_below K L P.val q P.prop
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.val.asIdeal Gal(L/K),
      ← Ideal.absNorm_relNorm (𝓞 K) (𝓞 L) P.val.asIdeal,Ideal.relNorm_eq_pow_of_isMaximal P.val.asIdeal q.asIdeal,map_pow]
  unfold fibreSum
  simp_rw [hnorm]
  rw [tsum_const,nsmul_eq_mul,Nat.card_congr (fibreEquiv K L q),Nat.card_coe_set_eq]

lemma fundamental (q: Places K) :
    (q.asIdeal.primesOver (𝓞 L)).ncard *
      (q.asIdeal.ramificationIdxIn (𝓞 L) * q.asIdeal.inertiaDegIn (𝓞 L)) = Module.finrank K L:=by
  rw [← IsGalois.card_aut_eq_finrank K L]
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(L/K)

noncomputable def ramified: Set (Places K):=below K L ''
  {P: Places L | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)}

omit [IsGalois K L] in
lemma ramified_finite: (ramified K L).Finite:=
  (Ideal.finite_factors (differentIdeal_ne_bot (A:=𝓞 K) (B:=𝓞 L))).image _

lemma unramified (q: Places K) (h: q ∉ ramified K L) :
    q.asIdeal.ramificationIdxIn (𝓞 L) = 1:=by
  obtain ⟨P,hP,hlo⟩:=Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) q.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q.asIdeal P Gal(L/K),Ideal.ramificationIdx_eq_one_iff]
  apply not_dvd_differentIdeal_iff.mp
  intro hd
  apply h
  let v: Places L:=⟨P,hP.isPrime,Ideal.ne_bot_of_mem_primesOver q.ne_bot ⟨hP.isPrime,hlo⟩⟩
  exact ⟨v,hd,HeightOneSpectrum.ext (P.over_def q.asIdeal).symm⟩

private noncomputable def term (s: ℝ):=(splitPrimes K L).indicator (fun q: Places K => (q.asIdeal.absNorm: ℝ)^(-s))
private noncomputable def error (q: Places K): ℝ:=
  (Module.finrank K L: ℝ) * ((q.asIdeal.absNorm: ℝ)^(-(2:ℝ)) +
    (ramified K L).indicator (fun _ => (1:ℝ)) q)

omit [IsGalois K L] in
private lemma error_nonneg (q: Places K): 0 ≤ error K L q:=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (Set.indicator_nonneg (by intros; norm_num) _))

omit [IsGalois K L] in
private lemma error_summable: Summable (error K L):=by
  have hfin: Summable ((ramified K L).indicator (fun _ => (1:ℝ))):=by
    apply summable_of_ne_finset_zero (s:=(ramified_finite K L).toFinset)
    exact fun n hn => Set.indicator_of_notMem (by simpa using hn) _
  exact ((SunDegreeOne.summable_norm_rpow K (by norm_num: (1:ℝ) < 2)).add hfin).mul_left _

private lemma local_bounds (q: Places K) {s: ℝ} (hs: 1 < s) :
    (Module.finrank K L: ℝ) * term K L s q ≤ fibreSum K L q s ∧
    fibreSum K L q s ≤ (Module.finrank K L: ℝ) * term K L s q + error K L q:=by
  classical
  let D: ℝ:=Module.finrank K L
  have hD: 0 ≤ D:=Nat.cast_nonneg _
  have hq: 0 < q.asIdeal.absNorm:=Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr q.ne_bot)
  let c:=(q.asIdeal.primesOver (𝓞 L)).ncard
  let e:=q.asIdeal.ramificationIdxIn (𝓞 L)
  let f:=q.asIdeal.inertiaDegIn (𝓞 L)
  have he: c*(e*f) = Module.finrank K L:=fundamental K L q
  have hpos: 0 < c*(e*f):=he ▸ Module.finrank_pos
  have hc: 0 < c:=Nat.pos_of_mul_pos_right hpos
  have hef: 0 < e*f:=Nat.pos_of_mul_pos_left hpos
  have hf: 0 < f:=Nat.pos_of_mul_pos_left hef
  have hcd: (c: ℝ) ≤ D:=by
    change (c: ℝ) ≤ (Module.finrank K L: ℝ)
    exact_mod_cast (he ▸ Nat.le_mul_of_pos_right c hef: c ≤ Module.finrank K L)
  rw [fibre_eq K L q]
  change D * term K L s q ≤ (c: ℝ) * ((q.asIdeal.absNorm^f: ℕ): ℝ)^(-s) ∧ _
  by_cases hsplit: q ∈ splitPrimes K L
  · have he1: e = 1:=hsplit.1
    have hf1: f = 1:=hsplit.2
    have hce: (c: ℝ) = D:=by
      dsimp only [D]
      exact_mod_cast (by simpa [he1,hf1] using he: c = Module.finrank K L)
    have ht: term K L s q = (q.asIdeal.absNorm: ℝ)^(-s):=Set.indicator_of_mem hsplit _
    change _ ∧ (c: ℝ)*((q.asIdeal.absNorm^f: ℕ): ℝ)^(-s) ≤ D*term K L s q + error K L q
    rw [ht,hf1,pow_one,hce]
    exact ⟨le_rfl,le_add_of_nonneg_right (error_nonneg K L q)⟩
  · have ht: term K L s q = 0:=Set.indicator_of_notMem hsplit _
    change _ ∧ (c: ℝ)*((q.asIdeal.absNorm^f: ℕ): ℝ)^(-s) ≤ D*term K L s q + error K L q
    rw [ht,mul_zero,zero_add]
    refine ⟨by positivity,?_⟩
    apply (mul_le_mul_of_nonneg_right hcd (by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ hD
    by_cases hb: q ∈ ramified K L
    · rw [Set.indicator_of_mem (show q ∈ (ramified K L) from hb)]
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_pow _ _ hq
      · linarith
    · rw [Set.indicator_of_notMem (show q ∉ (ramified K L) from hb),add_zero]
      have h2: 2 ≤ f:=by
        by_contra! hn
        exact hsplit ⟨unramified K L q hb,(by omega: f = 1)⟩
      rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
      have hf2: (2:ℝ) ≤ f:=by exact_mod_cast h2
      nlinarith [mul_nonneg (show 0 ≤ (f:ℝ)-2 by linarith) (show 0 ≤ s-1 by linarith)]

/-- The zeta sum of the completely split prime ideals. -/
noncomputable def splitSum (s: ℝ):=∑' q,term K L s q

private lemma compare {s: ℝ} (hs: 1 < s) :
    (Module.finrank K L: ℝ)*splitSum K L s ≤ SunIdealZeta.primeSum L s ∧
      SunIdealZeta.primeSum L s ≤ (Module.finrank K L: ℝ)*splitSum K L s + ∑' q,error K L q:=by
  have hg:=(SunDegreeOne.summable_norm_rpow L hs).hasSum.tsum_fiberwise (below K L)
  change HasSum (fun q => fibreSum K L q s) (SunIdealZeta.primeSum L s) at hg
  have ht: Summable (term K L s):=by
    apply (SunDegreeOne.summable_norm_rpow K hs).of_nonneg_of_le
    · exact Set.indicator_nonneg (by intros; positivity)
    · exact fun q => Set.indicator_le_self' (fun _ _ => by positivity) q
  have hd:=ht.mul_left (Module.finrank K L: ℝ)
  rw [← hg.tsum_eq]
  unfold splitSum
  rw [← tsum_mul_left,← hd.tsum_add (error_summable K L)]
  exact ⟨hd.tsum_le_tsum (fun q => (local_bounds K L q hs).1) hg.summable,
    hg.summable.tsum_le_tsum (fun q => (local_bounds K L q hs).2) (hd.add (error_summable K L))⟩

private lemma univ_sum (s: ℝ) :
    (univ: Set (Places K)).primeIdealZetaSum s = SunIdealZeta.primeSum K s:=by
  exact tsum_univ (fun P: Places K => (P.asIdeal.absNorm: ℝ)^(-s))

theorem split_density: (splitPrimes K L).HasDirichletDensity (Module.finrank K L: ℝ)⁻¹:=by
  obtain ⟨A,hA⟩:=SunIdealZeta.bounded_primeSum_add_log K
  obtain ⟨B,hB⟩:=SunIdealZeta.bounded_primeSum_add_log L
  let D: ℝ:=Module.finrank K L
  let E:=∑' q,error K L q
  let V (s: ℝ):=D*splitSum K L s - SunIdealZeta.primeSum K s
  have hbound: ∀ᶠ s: ℝ in 𝓝[>] 1,-A-B-E ≤ V s ∧ V s ≤ A+B:=by
    filter_upwards [hA,hB,self_mem_nhdsWithin] with s ha hb hs
    obtain ⟨h₁,h₂⟩:=compare K L hs
    change D*splitSum K L s ≤ _ at h₁
    change _ ≤ D*splitSum K L s + E at h₂
    dsimp only [V]
    obtain ⟨ha₁,ha₂⟩:=abs_le.mp ha
    obtain ⟨hb₁,hb₂⟩:=abs_le.mp hb
    constructor <;> linarith
  have hden: Tendsto (SunIdealZeta.primeSum K) (𝓝[>] 1) atTop:=by
    exact (SunPrimeDensity.tendsto_primeIdealZetaSum_atTop K).congr (fun s => univ_sum K s)
  have ht:=tendsto_bdd_div_atTop_nhds_zero (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hden
  have hd: D ≠ 0:=by dsimp [D]; exact_mod_cast (Module.finrank_pos (R:=K) (M:=L)).ne'
  have ht' :=(ht.add_const 1).div_const D
  apply (show Tendsto _ _ (𝓝 D⁻¹) from by simpa using ht').congr'
  filter_upwards [hden.eventually_gt_atTop 0] with s hs
  rw [univ_sum,Set.primeIdealZetaSum_def,tsum_subtype (splitPrimes K L) (fun P: Places K => (P.asIdeal.absNorm: ℝ)^(-s))]
  change (V s / SunIdealZeta.primeSum K s + 1) / D = splitSum K L s / _
  dsimp [V]
  field_simp [hs.ne']
  ring

/-- Removing finitely many prime ideals preserves Dirichlet density. -/
theorem density_sdiff_finite (S F: Set (Places K)) {δ: ℝ} (hS: S.HasDirichletDensity δ)
    (hF: F.Finite): (S \ F).HasDirichletDensity δ:=by
  classical
  let A:=S \ F
  let B:=S ∩ F
  have hB: B.Finite:=hF.subset (by exact Set.inter_subset_right)
  have hd: Disjoint A B:=by dsimp [A,B]; exact Set.disjoint_left.mpr (by rintro p ⟨_,h⟩ ⟨_,hf⟩; exact h hf)
  have hu: A ∪ B = S:=by dsimp [A,B]; ext p; simp only [mem_union,Set.mem_sdiff,mem_inter_iff]; tauto
  have he {s: ℝ} (hs: 1 < s): A.primeIdealZetaSum s + B.primeIdealZetaSum s = S.primeIdealZetaSum s:=by
    let w (P: Places K):=(P.asIdeal.absNorm: ℝ)^(-s)
    have ha (T: Set (Places K)): Summable (T.indicator w):=
      summable_subtype_iff_indicator.mp ((SunDegreeOne.summable_norm_rpow K hs).subtype T)
    have hsum (T: Set (Places K)): T.primeIdealZetaSum s = ∑' P,T.indicator w P:=tsum_subtype T w
    rw [hsum,hsum,hsum,← (ha A).tsum_add (ha B),← hu,Set.indicator_union_of_disjoint hd]
  have hden:=SunPrimeDensity.tendsto_primeIdealZetaSum_atTop K
  have hb:=tendsto_bdd_div_atTop_nhds_zero (b:=(0:ℝ)) (B:=(B.ncard: ℝ))
    (Eventually.of_forall (fun s => B.primeIdealZetaSum_nonneg s))
    (show ∀ᶠ s in 𝓝[>] (1:ℝ),B.primeIdealZetaSum s ≤ B.ncard from by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact B.primeIdealZetaSum_le_card_of_finite hB (by change 1 < s at hs; linarith)) hden
  apply (show Tendsto _ _ (𝓝 δ) from by simpa only [sub_zero] using hS.sub hb).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change S.primeIdealZetaSum s / _ - B.primeIdealZetaSum s / _ = A.primeIdealZetaSum s / _
  rw [← sub_div,← he hs,add_sub_cancel_right]
/-- The order of a Frobenius lift is divisible by the residue degree. -/
theorem inertiaDeg_dvd_orderOf (p: Places K) (Q: Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal]
    (σ: L ≃ₐ[K] L) (hσ: IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) ∣ orderOf σ:=by
  classical
  let k:=𝓞 K ⧸ p.asIdeal
  let E:=𝓞 L ⧸ Q
  let: Field k:=Ideal.Quotient.field p.asIdeal
  let: Field E:=Ideal.Quotient.field Q
  let: Fintype k:=Fintype.ofFinite _
  let F:=FiniteField.frobeniusAlgHom k E
  have hcard: Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Fintype.card k:=by
    rw [← Q.over_def p.asIdeal]; exact Nat.card_eq_fintype_card
  have hstep (x: 𝓞 L): Ideal.Quotient.mk Q (σ • x) = F (Ideal.Quotient.mk Q x):=by
    have h:=hσ.mk_apply x
    rw [hcard] at h
    exact h
  have iter (n: ℕ) (x: 𝓞 L) :
      Ideal.Quotient.mk Q ((σ^n) • x) = (F^n) (Ideal.Quotient.mk Q x):=by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,hstep,ih,pow_succ']; rfl
  rw [Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal Q,← FiniteField.orderOf_frobeniusAlgHom k E]
  apply orderOf_dvd_of_pow_eq_one
  ext x
  obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x
  simpa using (iter (orderOf σ) y).symm
end SunRelativeDensity

namespace SunCyclic
open NumberField IsDedekindDomain SunRelativeDensity
open scoped Pointwise

variable (K L: Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

private abbrev Place (F: Type) [Field F] [NumberField F]:=HeightOneSpectrum (𝓞 F)

private lemma stabilizer_le_iff_card {G: Type} [Group G] [Finite G] (D H: Subgroup G) :
    D ≤ H ↔ Nat.card D = Nat.card (D.subgroupOf H):=by
  constructor
  · exact fun h => (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv).symm
  · intro h
    have hle: D ⊓ H ≤ D:=inf_le_left
    have hc: Nat.card (D.subgroupOf H) = Nat.card (D ⊓ H: Subgroup G):=by
      let e: D.subgroupOf H ≃ (D ⊓ H: Subgroup G):=
        ⟨fun x => ⟨x.val.val,x.prop,x.val.prop⟩,
          fun x => ⟨⟨x.val,x.prop.2⟩,x.prop.1⟩,fun _ => rfl,fun _ => rfl⟩
      exact Nat.card_congr e
    exact inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge hle (h.trans hc).le)

private lemma stab_card (p: Place K) (Q: Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal] :
    Nat.card (MulAction.stabilizer Gal(L/K) Q) =
      Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K):=by
  let: Field (𝓞 K ⧸ p.asIdeal):=Ideal.Quotient.field _
  rw [Ideal.card_stabilizer_eq p.asIdeal Q (G:=Gal(L/K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(L/K)]

omit [IsAbelianGalois K L] in
private lemma card_restrict (H: Subgroup Gal(L/K)) (Q: Ideal (𝓞 L)) :
    Nat.card ((MulAction.stabilizer Gal(L/K) Q).subgroupOf H) =
      Nat.card (MulAction.stabilizer Gal(L/IntermediateField.fixedField H) Q):=by
  let e:=IntermediateField.subgroupEquivAlgEquiv H
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.toEquiv
  intro g
  change g.val ∈ MulAction.stabilizer Gal(L/K) Q ↔ e g ∈ MulAction.stabilizer _ Q
  rw [MulAction.mem_stabilizer_iff,MulAction.mem_stabilizer_iff]
  rfl

theorem split_iff (H: Subgroup Gal(L/K)) (p: Place K)
    (Q: Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal] :
    MulAction.stabilizer Gal(L/K) Q ≤ H ↔ p ∈ splitPrimes K (IntermediateField.fixedField H):=by
  let M:=IntermediateField.fixedField H
  let q: Ideal (𝓞 M):=Q.under (𝓞 M)
  let: q.LiesOver p.asIdeal:=Ideal.LiesOver.tower_bot Q q p.asIdeal
  let: q.IsMaximal:=Ideal.IsMaximal.under _ Q
  let v: Place M:=⟨q,inferInstance,
    Ideal.ne_bot_of_mem_primesOver p.ne_bot ⟨inferInstanceAs q.IsPrime,inferInstanceAs (q.LiesOver p.asIdeal)⟩⟩
  rw [stabilizer_le_iff_card,card_restrict K L,stab_card K L p Q,stab_card M L v Q,
    Ideal.ramificationIdx_tower q Q,Ideal.inertiaDeg_tower q Q]
  change _ ↔ p.asIdeal.ramificationIdxIn (𝓞 M) = 1 ∧ p.asIdeal.inertiaDegIn (𝓞 M) = 1
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal q Gal(M/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q Gal(M/K),mul_mul_mul_comm]
  have hpos:=Nat.mul_pos (Q.ramificationIdx_pos (𝓞 M)) (Q.inertiaDeg_pos (𝓞 M))
  rw [mul_eq_right₀ hpos.ne']
  exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩,
    fun ⟨h,h'⟩ => by rw [h,h',mul_one]⟩

end SunCyclic

namespace SunDistribution
open Filter NumberField IsDedekindDomain Set
open scoped Topology

private theorem invert {A: Type} [PartialOrder A] [Fintype A] [DecidableLE A]
    (f: A → ℝ → ℝ) (d: A → ℝ)
    (h: ∀ a: A,Tendsto (fun s => ∑ b with b ≤ a,f b s) (𝓝[>] 1)
      (𝓝 (∑ b with b ≤ a,d b))) :
    ∀ a,Tendsto (f a) (𝓝[>] 1) (𝓝 (d a)):=by
  classical
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let T:=Finset.univ.filter (fun b => b ≤ a)
    have ha: a ∈ T:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
    have hs: Tendsto (fun s => ∑ b ∈ T.erase a,f b s) (𝓝[>] 1)
        (𝓝 (∑ b ∈ T.erase a,d b)):=by
      apply tendsto_finsetSum
      intro b hb
      obtain ⟨hne,hle⟩:=Finset.mem_erase.mp hb
      exact ih b (lt_of_le_of_ne (Finset.mem_filter.mp hle).2 hne)
    have he (g: A → ℝ): ∑ b ∈ T,g b - ∑ b ∈ T.erase a,g b = g a:=by
      rw [← Finset.sum_erase_add _ g ha,add_sub_cancel_left]
    have ht:=(h a).sub hs
    rw [he d] at ht
    exact ht.congr (fun s => he (fun b => f b s))

variable (K: Type) [Field K] [NumberField K]
private abbrev Place:=HeightOneSpectrum (𝓞 K)

private theorem partition {A: Type} [Fintype A] [PartialOrder A] [DecidableLE A]
    (D: Place K → A) (a: A) {s: ℝ} (hs: 1 < s) :
    ∑ b with b ≤ a,primeIdealZetaSum {p: Place K | D p = b} s =
      primeIdealZetaSum {p: Place K | D p ≤ a} s:=by
  classical
  let w (p: Place K):=(p.asIdeal.absNorm: ℝ)^(-s)
  have hid (S: Set (Place K)): S.primeIdealZetaSum s = ∑' p,S.indicator w p:=
    tsum_subtype S w
  let F (b: A):={p: Place K | D p = b}.indicator w
  have hsum (b: A): Summable (F b):=
    summable_subtype_iff_indicator.mp ((SunDegreeOne.summable_norm_rpow K hs).subtype _)
  simp_rw [hid]
  rw [← Summable.tsum_finsetSum (f:=F) (fun b _ => hsum b)]
  apply tsum_congr
  intro p
  simp only [F,Set.indicator,Set.mem_ofPred_eq]
  rw [Finset.sum_ite_eq]
  simp

theorem exact_density {G: Type} [Group G] [Finite G]
    (D: Place K → Subgroup G)
    (h: ∀ H: Subgroup G,HasDirichletDensity {p: Place K | D p ≤ H}
      ((Nat.card H: ℝ) / Nat.card G)) (H: Subgroup G) :
    HasDirichletDensity {p: Place K | D p = H}
      ((Nat.card {g: G // Subgroup.zpowers g = H}: ℝ) / Nat.card G):=by
  classical
  let: Fintype G:=Fintype.ofFinite G
  let: Fintype (Subgroup G):=Fintype.ofFinite _
  let d (J: Subgroup G):=(Nat.card {g: G // Subgroup.zpowers g = J}: ℝ) / Nat.card G
  let f (J: Subgroup G) (s: ℝ):=primeIdealZetaSum {p: Place K | D p = J} s /
    (Set.univ: Set (Place K)).primeIdealZetaSum s
  apply invert f d _ H
  intro J
  have hc: ∑ I with I ≤ J,d I = (Nat.card J: ℝ) / Nat.card G:=by
    unfold d
    rw [← Finset.sum_div,← Nat.cast_sum]
    congr 2
    let S:=Finset.univ.filter (fun g: G => g ∈ J)
    have he:=Finset.sum_fiberwise_of_maps_to (s:=S) (t:=Finset.univ.filter (· ≤ J))
      (g:=Subgroup.zpowers) (fun g hg => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Subgroup.zpowers_le.mpr (Finset.mem_filter.mp hg).2⟩) (fun _ => (1: ℕ))
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    change _ = S.card
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext g
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun hg => ⟨Subgroup.zpowers_le.mp (hg ▸ (Finset.mem_filter.mp hI).2),hg⟩,And.right⟩
  rw [hc]
  apply (h J).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [f]
  rw [← Finset.sum_div,partition K D J hs]
end SunDistribution

namespace SunCyclic
open NumberField IsDedekindDomain SunRelativeDensity

open scoped Pointwise

variable (K L: Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

theorem full_order_density :
    ∃ (A: Set (HeightOneSpectrum (𝓞 K))) (δ: ℝ),0 < δ ∧ A.HasDirichletDensity δ ∧
      ∀ p ∈ A,∃ (Q: Ideal (𝓞 L)) (σ: L ≃ₐ[K] L),Q.IsMaximal ∧ Q.LiesOver p.asIdeal ∧
        IsArithFrobAt (𝓞 K) σ Q ∧ orderOf σ = Module.finrank K L:=by
  classical
  let: IsAbelianGalois K L:=IsAbelianGalois.of_isCyclic K L
  let P:=HeightOneSpectrum (𝓞 K)
  choose Q hQ hQP using fun p: P =>
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) p.asIdeal
  let D (p: P):=MulAction.stabilizer Gal(L/K) (Q p)
  have cumulative (H: Subgroup Gal(L/K)) :
      Set.HasDirichletDensity {p: P | D p ≤ H} ((Nat.card H: ℝ) / Nat.card Gal(L/K)):=by
    let M:=IntermediateField.fixedField H
    have hset: {p: P | D p ≤ H} = splitPrimes K M:=by
      ext p
      let: (Q p).IsMaximal:=hQ p
      let: (Q p).LiesOver p.asIdeal:=hQP p
      exact split_iff K L H p (Q p)
    have hd: Nat.card Gal(L/K) = Module.finrank K M * Nat.card H:=by
      rw [IsGalois.card_aut_eq_finrank,← IntermediateField.finrank_fixedField_eq_card H]
      exact (Module.finrank_mul_finrank K M L).symm
    have hh: 0 < Nat.card H:=Nat.card_pos
    have hr: (Nat.card H: ℝ) / Nat.card Gal(L/K) = (Module.finrank K M: ℝ)⁻¹:=by
      rw [hd,Nat.cast_mul]
      field_simp
    rw [hset,hr]
    exact split_density K M
  let G:={g: Gal(L/K) // Subgroup.zpowers g = ⊤}
  have gen: Nonempty G:=by
    obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=Gal(L/K))
    exact ⟨⟨g,top_unique fun x _ => hg x⟩⟩
  let δ:=(Nat.card G: ℝ) / Nat.card Gal(L/K)
  have hδ: 0 < δ:=by
    have hg: 0 < Nat.card G:=Nat.card_pos
    dsimp only [δ]
    exact div_pos (by exact_mod_cast hg) (by exact_mod_cast (Nat.card_pos (α:=Gal(L/K))))
  refine ⟨{p: P | D p = ⊤} \ ramified K L,δ,hδ,density_sdiff_finite K _ _
    (SunDistribution.exact_density K D cumulative ⊤) (ramified_finite K L),?_⟩
  intro p hp
  let: (Q p).IsMaximal:=hQ p
  let: (Q p).LiesOver p.asIdeal:=hQP p
  let t:=arithFrobAt (𝓞 K) Gal(L/K) (Q p)
  have ht: IsArithFrobAt (𝓞 K) t (Q p):=IsArithFrobAt.arithFrobAt _ _ _
  refine ⟨Q p,t,hQ p,hQP p,ht,Nat.dvd_antisymm ?_ ?_⟩
  · rw [← IsGalois.card_aut_eq_finrank K L]
    exact orderOf_dvd_natCard t
  have he:=unramified K L p hp.2
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal (Q p) Gal(L/K)] at he
  have hcard:=stab_card K L p (Q p)
  rw [show MulAction.stabilizer Gal(L/K) (Q p) = ⊤ from hp.1,Subgroup.card_top,
    IsGalois.card_aut_eq_finrank K L,he,one_mul] at hcard
  rw [hcard]
  exact inertiaDeg_dvd_orderOf K L p (Q p) t ht

end SunCyclic

namespace SunGenerators
open NumberField
lemma pick_prime {K: Type} [Field K] [NumberField K]
    (good: Ideal (𝓞 K) → Prop)
    (diverges: ∀ C: ℝ,∃ S: Finset (Ideal (𝓞 K)),C < ∑ P ∈ S,(P.absNorm: ℝ)⁻¹ ∧
      ∀ P ∈ S,P.IsMaximal ∧ good P) (bad: Finset ℕ) :
    ∃ P: Ideal (𝓞 K),P.absNorm.Prime ∧ P.absNorm ∉ bad ∧ good P:=by
  classical
  obtain ⟨C,hC⟩:=SunDegreeOne.composite_bound K
  let small:=(Ideal.finite_setOfPred_absNorm_le (S:=𝓞 K) (bad.sup id)).toFinset
  let wt (P: Ideal (𝓞 K)):=(P.absNorm: ℝ)⁻¹
  obtain ⟨S,hlarge,hg⟩:=diverges (C + ∑ P ∈ small,wt P)
  by_contra! h
  have h₁: ∑ P ∈ S \ small,wt P ≤ C:=by
    apply hC
    intro P hP
    obtain ⟨hS,hs⟩:=Finset.mem_sdiff.mp hP
    refine ⟨(hg P hS).1,fun hp => ?_⟩
    apply hs
    change P ∈ (Ideal.finite_setOfPred_absNorm_le _).toFinset
    simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact Finset.le_sup (f:=id) (by
      by_contra hb
      exact h P hp hb (hg P hS).2)
  have h₂: ∑ P ∈ S ∩ small,wt P ≤ ∑ P ∈ small,wt P:=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; positivity)
  have he:=Finset.sum_inter_add_sum_sdiff S small wt
  change C + ∑ P ∈ small,wt P < ∑ P ∈ S,wt P at hlarge
  linarith

end SunGenerators

/- # S-units and their valuations -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8454bdd54eb083edd07c94bd8ae70cd02144513f/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R1.H1.lean#L4271-L4315 (via LTS Wiki)
section DedekindDomain

open IsDedekindDomain

variable {R: Type*} [CommRing R] [IsDedekindDomain R]
  {K: Type*} [Field K] [Algebra R K] [IsFractionRing R K]
lemma Set.unit_mono {S T: Set (HeightOneSpectrum R)} (hST: S ⊆ T): S.unit K ≤ T.unit K:=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)
/-- The `Multiplicative ℤ`-valued valuation of a unit is determined by the `ℤᵐ⁰`-valued one. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v: HeightOneSpectrum R)
    (u: Kˣ) (m: Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u: K) = (m: WithZero (Multiplicative ℤ)):=by
  rw [← WithZero.coe_inj,valuationOfNeZero_eq]
end DedekindDomain

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8454bdd54eb083edd07c94bd8ae70cd02144513f/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R1.H1.lean#L5182-L5318 (via LTS Wiki)
/-- A commutative group is finitely generated iff it is finitely generated as a `ℤ`-module. -/
theorem Module.finite_int_additive (G: Type*) [CommGroup G] [Group.FG G] :
    Module.Finite ℤ (Additive G):=
  Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr ‹_›)

theorem Group.fg_of_module_finite_int {G: Type*} [CommGroup G]
    (h: Module.Finite ℤ (Additive G)): Group.FG G:=
  AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp h)

theorem Subgroup.fg_of_commGroup_fg {G: Type*} [CommGroup G] [Group.FG G] (H: Subgroup G) :
    Group.FG H:=
  have: Module.Finite ℤ (Additive G):=Module.finite_int_additive G
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R:=ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)

theorem Group.fg_of_fg_ker_of_fg_range {G H: Type*} [Group G] [Group H] (φ: G →* H)
    (hker: Group.FG φ.ker) (hrange: Group.FG φ.range): Group.FG G:=by
  obtain ⟨T,hT,hTfin⟩:=Group.fg_iff.mp hrange
  obtain ⟨S,hS,hSfin⟩:=Group.fg_iff.mp hker
  set σ: φ.range → G:=Function.surjInv φ.rangeRestrict_surjective with hσ
  set U: Set G:=σ '' T ∪ (φ.ker.subtype '' S) with hU
  refine Group.fg_iff.mpr ⟨U,?_,(hTfin.image σ).union (hSfin.image _)⟩
  -- the kernel is contained in the closure of `U`
  have hkerle: φ.ker ≤ Subgroup.closure U:=by
    calc φ.ker = (⊤ : Subgroup φ.ker).map φ.ker.subtype:=by
          rw [← MonoidHom.range_eq_map,Subgroup.range_subtype]
      _ = (Subgroup.closure S).map φ.ker.subtype:=by rw [hS]
      _ = Subgroup.closure (φ.ker.subtype '' S):=MonoidHom.map_closure ..
      _ ≤ Subgroup.closure U:=Subgroup.closure_mono Set.subset_union_right
  -- the closure of `U` surjects onto the range
  have hmap: (Subgroup.closure U).map φ.rangeRestrict = ⊤ :=by
    rw [eq_top_iff,← hT]
    refine (Subgroup.closure_mono ?_).trans_eq (MonoidHom.map_closure ..).symm
    intro t ht
    exact ⟨σ t,Set.mem_union_left _ ⟨t,ht,rfl⟩,Function.surjInv_eq _ t⟩
  -- conclude via `comap_map_eq`
  have h:=Subgroup.comap_map_eq φ.rangeRestrict (Subgroup.closure U)
  rw [hmap,Subgroup.comap_top,MonoidHom.ker_rangeRestrict,
    sup_eq_left.mpr hkerle] at h
  exact h.symm

/-- A finitely generated commutative group of finite exponent is finite. -/
theorem CommGroup.finite_of_fg_of_pow_eq_one {G: Type*} [CommGroup G] [Group.FG G] (n: ℕ)
    [NeZero n] (hn: ∀ x: G,x ^ n = 1): Finite G:=by
  let _: Module (ZMod n) (Additive G):=AddCommGroup.zmodModule (n:=n) hn
  have h₁: Module.Finite ℤ (Additive G):=
    Module.Finite.iff_addGroup_fg.mpr (by rwa [AddGroup.fg_iff_mul_fg])
  have h₂: Module.Finite (ZMod n) (Additive G):=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod n) (Additive G)
  have:=Module.finite_of_finite (ZMod n) (M:=Additive G)
  exact Finite.of_equiv _ (Additive.toMul (α:=G))

/-- The group of `n`-th power classes of a finitely generated commutative group is finite. -/
theorem CommGroup.finite_modPow {G: Type*} [CommGroup G] [Group.FG G] (n: ℕ) [NeZero n] :
    Finite (G ⧸ (powMonoidHom n: G →* G).range):=by
  have: Group.FG (G ⧸ (powMonoidHom n: G →* G).range):=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  refine finite_of_fg_of_pow_eq_one n fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g => exact (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩

namespace IsDedekindDomain

variable {R: Type*} [CommRing R] [IsDedekindDomain R] (K: Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (S: Set (HeightOneSpectrum R))

/-- The tuple of `v`-adic valuations of an `S`-unit at the primes `v ∈ S`. -/
noncomputable def sUnitValuation: S.unit K →* (S → Multiplicative ℤ) where
  toFun x v:=(v: HeightOneSpectrum R).valuationOfNeZero (x: Kˣ)
  map_one' :=funext fun _ ↦ map_one _
  map_mul' x y:=by simp only [Subgroup.coe_mul,map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x: S.unit K) (v: S) :
    sUnitValuation K S x v = (v: HeightOneSpectrum R).valuationOfNeZero (x: Kˣ):=
  rfl

/-- The kernel of `sUnitValuation` consists of the `∅`-units,i.e. of the units of `R`. -/
theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K):=by
  ext x
  simp only [MonoidHom.mem_ker,funext_iff,Pi.one_apply,sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_,fun hx v ↦ ?_⟩
  · by_cases hv: v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x: Kˣ) 1).mp (hx ⟨v,hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x: Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in
/-- The `∅`-units of `K` are the units of `R`. -/
noncomputable def unitsEquivEmptyUnit: Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K:=
  let e₁: R ≃ₐ[R] (⊥ : Subalgebra R K):=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂: (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K:=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

theorem fg_sUnit [Group.FG Rˣ] (hS: S.Finite): Group.FG (S.unit K):=by
  have: Finite S:=hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have: Group.FG ((∅ : Set (HeightOneSpectrum R)).unit K):=
    Group.fg_of_surjective (f:=(unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle: (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K:=Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f:=(Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

end IsDedekindDomain

/- # Rank computations in finitely generated commutative groups -/

namespace RamificationRank

variable {G H: Type} [CommGroup G] [CommGroup H]

noncomputable abbrev rank (G: Type) [CommGroup G]:=Module.finrank ℤ (Additive G)

theorem rank_congr (e: G ≃* H): rank G = rank H:=
  (MulEquiv.toAdditive e).toIntLinearEquiv.finrank_eq

theorem rank_le [Group.FG H] (f: G →* H) (hf: Function.Injective f): rank G ≤ rank H:=by
  let: Module.Finite ℤ (Additive H):=Module.finite_int_additive _
  exact LinearMap.finrank_le_finrank_of_injective
    (f:=(MonoidHom.toAdditive f).toIntLinearMap) (fun _ _ h => hf h)

theorem rank_add [Group.FG G] (f: G →* H): rank f.range + rank f.ker = rank G:=by
  let: Module.Finite ℤ (Additive G):=Module.finite_int_additive _
  let F:=(MonoidHom.toAdditive f).toIntLinearMap
  have h:=F.ker.finrank_quotient_add_finrank
  rw [F.quotKerEquivRange.finrank_eq] at h
  exact h

theorem rank_pi (I: Type) [Fintype I]: rank (I → Multiplicative ℤ) = Fintype.card I:=by
  let e: Additive (I → Multiplicative ℤ) ≃+ (I → ℤ):={
    toFun:=fun x i => (x.toMul i).toAdd
    invFun:=fun x => Additive.ofMul (fun i => Multiplicative.ofAdd (x i))
    left_inv:=fun _ => rfl
    right_inv:=fun _ => rfl
    map_add' :=fun _ _ => rfl }
  exact e.toIntLinearEquiv.finrank_eq.trans (Module.finrank_pi _)

end RamificationRank

/- # Integral orders at primes of number fields -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

abbrev PrimeOf (K: Type) [Field K] [NumberField K]:=HeightOneSpectrum (𝓞 K)
variable {K: Type} [Field K] [NumberField K]

noncomputable def ord (v: PrimeOf K) (x: Kˣ): ℤ:=-(v.valuationOfNeZero x).toAdd

theorem ord_mul (v: PrimeOf K) (x y: Kˣ): ord v (x*y) = ord v x + ord v y:=by
  simp [ord,add_comm]

theorem ord_zpow (v: PrimeOf K) (x: Kˣ) (n: ℤ): ord v (x^n) = n * ord v x:=by
  simp [ord]

theorem ord_pow (v: PrimeOf K) (x: Kˣ) (n: ℕ): ord v (x^n) = n * ord v x:=by
  simp [ord]

theorem ord_zero_iff (v: PrimeOf K) (x: Kˣ): ord v x = 0 ↔ v.valuation K (x: K) = 1:=by
  rw [ord,neg_eq_zero,← WithZero.coe_one,← v.valuationOfNeZero_eq_iff]
  rfl

theorem ord_formula (v: PrimeOf K) {a: 𝓞 K} (x: Kˣ) (hx: (x: K) = a) :
    ord v x = (multiplicity v.asIdeal (Ideal.span {a}): ℤ):=by
  have ha: a ≠ 0:=by intro h; exact x.ne_zero (by rw [hx,h]; rfl)
  have h:=v.valuationOfNeZero_eq x
  rw [hx,v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity ha] at h
  have he:=WithZero.coe_inj.mp h
  exact neg_eq_iff_eq_neg.mpr he

theorem ord_support (x: Kˣ): {v: PrimeOf K | ord v x ≠ 0}.Finite:=by
  obtain ⟨a,b,hb,he⟩:=IsFractionRing.div_surjective (𝓞 K) (x: K)
  have ha: a ≠ 0:=by intro h; exact x.ne_zero (by rw [← he,h,map_zero,zero_div])
  have ha' : Ideal.span {a} ≠ 0:=by simp [ha]
  have hb' : Ideal.span {b} ≠ 0:=by simp [nonZeroDivisors.ne_zero hb]
  refine ((Ideal.finite_factors ha').union (Ideal.finite_factors hb')).subset ?_
  intro v hv
  by_contra h
  apply hv
  rw [ord_zero_iff,← he,map_div₀]
  exact (congrArg₂ (· / ·) (v.valuation_eq_one_iff_notMem.mpr
    (fun hm => h (Or.inl (Ideal.dvd_span_singleton.mpr hm))))
    (v.valuation_eq_one_iff_notMem.mpr
    (fun hm => h (Or.inr (Ideal.dvd_span_singleton.mpr hm))))).trans (by simp)

theorem ord_single (v w: PrimeOf K) [Decidable (v = w)] :
    multiplicity v.asIdeal w.asIdeal = if v = w then 1 else 0:=by
  split
  · subst w
    simp
  · rename_i h
    apply multiplicity_eq_zero.mpr
    intro hd
    exact h (HeightOneSpectrum.ext (Ideal.IsMaximal.eq_of_le (inferInstanceAs w.asIdeal.IsMaximal)
      v.isPrime.ne_top (Ideal.dvd_iff_le.mp hd)).symm)

end TameUnits

/- # Prime generators after allowing a fixed finite set of exceptional primes -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
variable {K: Type} [Field K] [NumberField K]

theorem make_unit (I: Ideal (𝓞 K)) (hi: I ≠ 0) (h: I.IsPrincipal) :
    ∃ x: Kˣ,∀ v: PrimeOf K,ord v x = multiplicity v.asIdeal I:=by
  obtain ⟨a,ha⟩:=h.principal
  have hne: (a: K) ≠ 0:=by
    intro h0
    have he: a = 0:=RingOfIntegers.ext h0
    exact hi (by rw [ha,he]; simp)
  refine ⟨Units.mk0 a hne,fun v => ?_⟩
  rw [ha]
  exact ord_formula v _ rfl

theorem single_power (v: PrimeOf K) :
    ∃ x: Kˣ,ord v x = (Nat.card (ClassGroup (𝓞 K)): ℤ) ∧
      ∀ w: PrimeOf K,w ≠ v → ord w x = 0:=by
  let n:=Nat.card (ClassGroup (𝓞 K))
  have h:=mem_nonZeroDivisors_of_ne_zero v.prime.ne_zero
  have hp: (v.asIdeal ^ n).IsPrincipal:=by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem h n)).mp
    change ClassGroup.mk0 ((⟨v.asIdeal,h⟩: (Ideal (𝓞 K))⁰)^n) = 1
    rw [map_pow]
    exact pow_card_eq_one'
  obtain ⟨x,hx⟩:=make_unit _ (pow_ne_zero n v.prime.ne_zero) hp
  refine ⟨x,by rw [hx,multiplicity_pow_self v.prime.ne_zero v.prime.not_isUnit],?_⟩
  intro w hw
  apply (hx w).trans
  rw [Int.natCast_eq_zero,multiplicity_eq_zero]
  intro hd
  classical
  have ht:=multiplicity_eq_zero.mp (show multiplicity w.asIdeal v.asIdeal = 0 by
    rw [ord_single,if_neg hw])
  exact ht (w.prime.dvd_of_dvd_pow hd)

def PrincipalOutside (S: Set (PrimeOf K)): Prop:=
  ∀ v ∉ S,∃ x: Kˣ,ord v x = 1 ∧ ∀ w ∉ S,w ≠ v → ord w x = 0

theorem principal_outside (K: Type) [Field K] [NumberField K] :
    ∃ S: Set (PrimeOf K),S.Finite ∧ PrincipalOutside S:=by
  classical
  choose J hJ using (ClassGroup.mk0_surjective (R:=𝓞 K))
  let bad (c: ClassGroup (𝓞 K)):={w: PrimeOf K | w.asIdeal ∣ (J c).val}
  refine ⟨⋃ c,bad c,Set.finite_iUnion fun c =>
    Ideal.finite_factors (nonZeroDivisors.ne_zero (J c).property),?_⟩
  intro v hv
  let I: (Ideal (𝓞 K))⁰:=⟨v.asIdeal,mem_nonZeroDivisors_of_ne_zero v.prime.ne_zero⟩
  let c:=(ClassGroup.mk0 I)⁻¹
  have hp: (I * J c).val.IsPrincipal:=by
    apply (ClassGroup.mk0_eq_one_iff (I * J c).property).mp
    change ClassGroup.mk0 (I * J c) = 1
    rw [map_mul,hJ,mul_inv_cancel]
  have hn:=nonZeroDivisors.ne_zero (I * J c).property
  obtain ⟨x,hx⟩:=make_unit _ hn hp
  have he (w: PrimeOf K) (hw: w ∉ ⋃ j,bad j): ord w x = if w = v then 1 else 0:=by
    have hh: ¬ w.asIdeal ∣ (J c).val:=fun h => hw (Set.mem_iUnion.mpr ⟨c,h⟩)
    rw [hx]
    change (multiplicity w.asIdeal (v.asIdeal * (J c).val): ℤ) = _
    rw [multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime hn),
      multiplicity_eq_zero.mpr hh,add_zero,ord_single]
    split <;> simp
  exact ⟨x,(he v hv).trans (if_pos rfl),fun w hw hne => (he w hw).trans (if_neg hne)⟩

theorem PrincipalOutside.mono {S T: Set (PrimeOf K)} (h: PrincipalOutside S)
    (ht: S ⊆ T): PrincipalOutside T:=by
  intro v hv
  obtain ⟨x,hx,he⟩:=h v (mt (@ht v) hv)
  exact ⟨x,hx,fun w hw => he w (mt (@ht w) hw)⟩

end TameUnits

/- # Size of the quotient by powers in a finitely generated group -/
namespace RamificationRank
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8454bdd54eb083edd07c94bd8ae70cd02144513f/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.lean#L55-L154 (via LTS Wiki)
lemma index_range_nsmul_eq {A: Type*} [AddCommGroup A] [Module.Finite ℤ A] (m: ℕ) :
    (nsmulAddMonoidHom (α:=A) m).range.index =
      (nsmulAddMonoidHom (α:=A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A:=by
  set T:=Submodule.torsion ℤ A
  have hr: Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A:=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj: Function.Surjective T.mkQ:=T.mkQ_surjective
  set H:=(nsmulAddMonoidHom (α:=A) m).range
  set f: A →+ A ⧸ T:=T.mkQ.toAddMonoidHom
  have hmap: H.map f = (nsmulAddMonoidHom (α:=A ⧸ T) m).range:=by
    ext x
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨f z,(map_nsmul f m z).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩:=hsurj y
      exact ⟨m • z,⟨z,rfl⟩,map_nsmul f m z⟩
  have hfree: (H.map f).index = m ^ Module.finrank ℤ A:=by
    rw [hmap,AddSubgroup.index_range_nsmul (A ⧸ T) m,hr]
  have hker: f.ker = T.toAddSubgroup:=by
    ext x
    simp [f,AddMonoidHom.mem_ker]
  have hrange: f.range = ⊤ :=AddMonoidHom.range_eq_top.mpr hsurj
  have h1: (H.map f).index = (H ⊔ f.ker).index:=by
    rw [AddSubgroup.index_map,hrange,AddSubgroup.index_top,mul_one]
  have h2: H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index:=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3: H.relIndex (H ⊔ f.ker) = H.relIndex f.ker:=by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K:=H) (H:=f.ker)
  rw [← h2,h3,← h1,hfree,hker]

lemma relIndex_torsion_eq_card_torsion {A: Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {m: ℕ} (hm: 0 < m) :
    (nsmulAddMonoidHom (α:=A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup =
      Nat.card {a: A // m • a = 0}:=by
  set T:=Submodule.torsion ℤ A
  have hfinT: Finite T:=Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have hproj: Module.Projective ℤ (A ⧸ T):=Module.Projective.of_free
  obtain ⟨s,hs⟩:=Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  set ψ: T →+ T:=nsmulAddMonoidHom m
  have hsub: (nsmulAddMonoidHom (α:=A) m).range.addSubgroupOf T.toAddSubgroup = ψ.range:=by
    ext t
    constructor
    · rintro ⟨a,ha⟩
      have hma: m • a = (t: A):=ha
      have hb_mem: a - s (T.mkQ a) ∈ T:=by
        have hker: a - s (T.mkQ a) ∈ LinearMap.ker T.mkQ:=by
          rw [LinearMap.mem_ker,map_sub]
          have hcomp: T.mkQ (s (T.mkQ a)) = T.mkQ a:=
            congrFun (congrArg DFunLike.coe hs) (T.mkQ a)
          rw [hcomp,sub_self]
        exact (SetLike.ext_iff.mp (Submodule.ker_mkQ T) (a - s (T.mkQ a))).mp hker
      refine ⟨⟨a - s (T.mkQ a),hb_mem⟩,Subtype.ext ?_⟩
      change m • (a - s (T.mkQ a)) = (t: A)
      have hs0: m • s (T.mkQ a) = 0:=by
        have h1: m • s (T.mkQ a) = s (T.mkQ (m • a)):=by
          rw [← map_nsmul,← map_nsmul]
        have ht0: T.mkQ (t: A) = 0:=LinearMap.mem_ker.mp ((Submodule.ker_mkQ T).symm ▸ t.2)
        rw [h1,hma,ht0,map_zero]
      rw [smul_sub,hs0,sub_zero,hma]
    · rintro ⟨u,rfl⟩
      exact ⟨(u: A),rfl⟩
  have hrel: (nsmulAddMonoidHom (α:=A) m).range.relIndex T.toAddSubgroup = ψ.range.index:=by
    change ((nsmulAddMonoidHom (α:=A) m).range.addSubgroupOf T.toAddSubgroup).index = ψ.range.index
    rw [hsub]
  rw [hrel]
  have h1: ψ.range.index * Nat.card ψ.range = Nat.card T:=AddSubgroup.index_mul_card ψ.range
  have h2: ψ.ker.index * Nat.card ψ.ker = Nat.card T:=AddSubgroup.index_mul_card ψ.ker
  have hiso: ψ.ker.index = Nat.card ψ.range:=by
    change Nat.card (T ⧸ ψ.ker) = Nat.card ψ.range
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
  have hpos: 0 < Nat.card ψ.range:=by
    have: Finite ψ.range:=Subtype.finite
    have: Nonempty ψ.range:=⟨⟨0,ψ.range.zero_mem⟩⟩
    exact Nat.card_pos
  have hind: ψ.range.index = Nat.card ψ.ker:=by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1,← h2,hiso,mul_comm]
  rw [hind]
  refine Nat.card_congr
    { toFun:=fun x ↦ ⟨x.1.1,by
        have hx: m • x.1 = 0:=x.2
        exact congrArg Subtype.val hx⟩
      invFun:=fun y ↦ ⟨⟨y.1,by
        rw [Submodule.mem_torsion_iff]
        refine ⟨⟨(m: ℤ),mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm.ne')⟩,?_⟩
        change (m: ℤ) • y.1 = 0
        rw [natCast_zsmul]
        exact y.2⟩,Subtype.ext y.2⟩
      left_inv:=fun _ ↦ rfl
      right_inv:=fun _ ↦ rfl }

lemma card_quotient_nsmul_eq {A: Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {m: ℕ} (hm: 0 < m) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) m).range) =
      m ^ Module.finrank ℤ A * Nat.card {a: A // m • a = 0}:=by
  change (nsmulAddMonoidHom (α:=A) m).range.index = _
  rw [index_range_nsmul_eq m,relIndex_torsion_eq_card_torsion hm,mul_comm]

abbrev power (G: Type) [CommGroup G] (n: ℕ):=(powMonoidHom n: G →* G)

theorem cardinal (G: Type) [CommGroup G] [Group.FG G] {n: ℕ} (hn: 0 < n) :
    Nat.card (G ⧸ (power G n).range) = n ^ rank G * Nat.card (power G n).ker:=by
  let: Module.Finite ℤ (Additive G):=Module.finite_int_additive _
  exact card_quotient_nsmul_eq (A:=Additive G) hn

end RamificationRank

/- # The S-unit rank and the size of the power quotient -/

namespace RamificationRank
open scoped nonZeroDivisors
variable {G: Type} [CommGroup G]

theorem rank_full [Group.FG G] (H: Subgroup G)
    {n: ℕ} (hn: 0 < n) (h: ∀ x: G,x ^ n ∈ H): rank H = rank G:=by
  let φ:=power G n
  let F:=(MonoidHom.toAdditive φ).toIntLinearMap
  have he: F.ker ≤ Submodule.torsion ℤ (Additive G):=by
    intro x hx
    refine ⟨⟨(n: ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩,?_⟩
    rw [Submonoid.smul_def,natCast_zsmul]
    exact hx
  have hh: rank φ.range = rank G:=
    F.quotKerEquivRange.finrank_eq.symm.trans (finrank_quotient_eq_of_le_torsion he)
  refine le_antisymm (rank_le H.subtype H.subtype_injective) ?_
  let: Group.FG H:=Subgroup.fg_of_commGroup_fg _
  have hsub: φ.range ≤ H:=by rintro _ ⟨x,rfl⟩; exact h x
  exact hh.ge.trans (rank_le (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub))

end RamificationRank

namespace TameUnits
open RamificationRank NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K]

theorem ord_criterion {S: Set (PrimeOf K)} {x: Kˣ} :
    x ∈ S.unit K ↔ ∀ v ∉ S,ord v x = 0:=by
  simp only [ord_zero_iff]
  rfl

theorem powers_in_range (S: Set (PrimeOf K)) [Fintype S] (x: S → Multiplicative ℤ) :
    x ^ Nat.card (ClassGroup (𝓞 K)) ∈ (sUnitValuation K S).range:=by
  classical
  choose u hu hu' using fun v: S => single_power v.val
  have hx (i: S): u i ∈ S.unit K:=ord_criterion.mpr fun w hw =>
    hu' _ _ (fun e => hw (e.symm ▸ i.property))
  let f (i: S): S.unit K:=⟨u i,hx i⟩
  refine ⟨∏ i,f i ^ (-(x i).toAdd),?_⟩
  ext i
  rw [map_prod,Finset.prod_apply,Finset.prod_eq_single i]
  · rw [map_zpow,Pi.pow_apply,Pi.pow_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow,toAdd_pow,Int.nsmul_eq_mul,smul_eq_mul]
    change -(x i).toAdd * (i.val.valuationOfNeZero (u i)).toAdd =
      (Nat.card (ClassGroup (𝓞 K)): ℤ) * (x i).toAdd
    have hi:=hu i
    unfold ord at hi
    rw [← hi]
    ring
  · intro j _ hji
    rw [map_zpow,Pi.pow_apply]
    have he: sUnitValuation K S (f j) i = 1:=by
      exact neg_eq_zero.mp (hu' j i (fun e => hji (Subtype.ext e.symm)))
    rw [he,one_zpow]
  · simp

theorem rank_units (S: Set (PrimeOf K)) [Fintype S] :
    rank (S.unit K) = Fintype.card S + NumberField.Units.rank K:=by
  let: Group.FG (𝓞 K)ˣ:=Group.fg_of_module_finite_int inferInstance
  let: Group.FG (S.unit K):=fg_sUnit K S (Set.toFinite S)
  have h:=rank_add (sUnitValuation K S)
  rw [rank_full _ Nat.card_pos (powers_in_range S),rank_pi,ker_sUnitValuation] at h
  have hle: (∅ : Set (PrimeOf K)).unit K ≤ S.unit K:=Set.unit_mono S.empty_subset
  rw [rank_congr (Subgroup.subgroupOfEquivOfLe hle),
    ← rank_congr (unitsEquivEmptyUnit (𝓞 K) K)] at h
  exact h.symm.trans (congrArg _ (NumberField.Units.finrank_eq K))

end TameUnits

/- # The cyclic norm element in characteristic p -/

namespace RamificationRank
open Polynomial Finset

variable {p: ℕ} [hp: Fact p.Prime]

theorem poly_identity: ((X: (ZMod p)[X]) - 1) ^ (p-1) = ∑ i ∈ range p,X^i:=by
  apply mul_right_cancel₀ (X_sub_C_ne_zero 1)
  rw [map_one,← pow_succ,Nat.sub_add_cancel hp.out.one_le,sub_pow_char,one_pow,geom_sum_mul]

theorem norm_identity {A: Type} [Ring A] [Algebra (ZMod p) A] (x: A) :
    (x-1) ^ (p-1) = ∑ i ∈ range p,x^i:=by
  simpa only [map_pow,map_sub,map_one,map_sum,aeval_X] using
    congrArg (aeval x) (poly_identity (p:=p))

variable {G: Type} [CommGroup G]

def diff (σ: G →* G):=σ / MonoidHom.id G

theorem nil_difference (he: ∀ x: G,x ^ p = 1)
    (σ: G →* G) (hn: ∀ x: G,∏ i ∈ range p,σ^[i] x = 1) (x: G) :
    (diff σ)^[p-1] x = 1:=by
  let: Module (ZMod p) (Additive G):=AddCommGroup.zmodModule (n:=p) he
  let A:=(MonoidHom.toAdditive σ).toZModLinearMap p
  have h1 (k): (A^k) (Additive.ofMul x) = Additive.ofMul (σ^[k] x):=by
    rw [Module.End.pow_apply]
    rfl
  have h2 (k): ((A-1)^k) (Additive.ofMul x) = Additive.ofMul ((diff σ)^[k] x):=by
    rw [Module.End.pow_apply]
    rfl
  apply Additive.ofMul.injective
  rw [← h2,norm_identity (p:=p),LinearMap.sum_apply]
  simp only [h1,← ofMul_prod,hn]

end RamificationRank

/- # Counting through successive cyclic differences -/

namespace RamificationRank
open Finset
variable {G I: Type} [CommGroup G] [Finite I]

theorem successive (d: G →* G) (f: I → G) (h: ∀ x,∃ i y,x = f i * d y) (n: ℕ) :
    ∃ (J: Type) (_: Finite J),Nat.card J = (Nat.card I)^n ∧
      ∃ g: J → G,∀ x,∃ j y,x = g j * d^[n] y:=by
  induction n with
  | zero =>
    exact ⟨Unit,inferInstance,by simp,fun _ => 1,fun x => ⟨(),x,by simp⟩⟩
  | succ n ih =>
    obtain ⟨J,_,hJ,g,hg⟩:=ih
    refine ⟨J × I,inferInstance,by rw [Nat.card_prod,hJ,pow_succ],
      fun a => f a.2 * d (g a.1),fun x => ?_⟩
    obtain ⟨i,y,hy⟩:=h x
    obtain ⟨j,z,hz⟩:=hg y
    exact ⟨(j,i),z,by rw [hy,hz,map_mul,mul_assoc,Function.iterate_succ_apply']⟩

variable {p: ℕ} [hp: Fact p.Prime]

theorem size_bound [Group.FG G] (σ: G →* G)
    (hn: ∀ x: G,∏ i ∈ range p,σ^[i] x = 1)
    (f: I → G) (h: ∀ x,∃ i y,x = f i * diff σ y) :
    p ^ rank G * Nat.card (power G p).ker ≤ (Nat.card I)^(p-1):=by
  let B:=(power G p).range
  let q:=QuotientGroup.mk' B
  let s: (G ⧸ B) →* (G ⧸ B):=QuotientGroup.map B B σ (by
    rintro _ ⟨x,rfl⟩
    exact ⟨σ x,(map_pow σ x p).symm⟩)
  have hq: Function.Semiconj q σ s:=fun _ => rfl
  have hd: Function.Semiconj q (diff σ) (diff s):=by
    intro x
    change q (σ x / x) = s (q x) / q x
    rw [map_div,hq x]
  have he (x: G ⧸ B): x ^ p = 1:=by
    obtain ⟨a,rfl⟩:=QuotientGroup.mk'_surjective B x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  have hm (x: G ⧸ B): ∏ i ∈ range p,s^[i] x = 1:=by
    obtain ⟨a,rfl⟩:=QuotientGroup.mk'_surjective B x
    exact (Finset.prod_congr rfl fun i _ => (hq.iterate_right i a).symm).trans
      (by rw [← map_prod,hn,map_one])
  obtain ⟨J,_,hJ,g,hg⟩:=successive (diff σ) f h (p-1)
  have ho: Function.Surjective (q ∘ g):=by
    intro b
    obtain ⟨a,rfl⟩:=QuotientGroup.mk'_surjective B b
    obtain ⟨j,y,hj⟩:=hg a
    refine ⟨j,?_⟩
    change q (g j) = q a
    rw [hj,map_mul,hd.iterate_right,nil_difference he s hm,mul_one]
  rw [← cardinal G hp.out.pos,← hJ]
  exact Nat.card_le_card_of_surjective _ ho

end RamificationRank

/- # Encoding a difference quotient by power classes in the base -/

namespace RamificationRank

variable {W M U R: Type} [CommGroup W] [CommGroup M] [CommGroup U] [CommGroup R]
    {p: ℕ}

theorem encode_difference (d: W →* W) (D: M →* W) (N: M →* U)
    (q: W → R) (b: U →* R) (hb: Function.Surjective b) (he: ∀ r: R,r ^ p = 1)
    (hN: ∀ x: M,b (N x) = 1)
    (hD: ∀ v w,q v = q w → ∃ m,D m = v / w)
    (hk: ∀ m: M,N m ∈ (power U p).range → ∃ v,d v = D m) :
    ∃ f: (U ⧸ (power U p).range) → W,∀ v,∃ i w,v = f i * d w:=by
  classical
  choose u hu using hb
  let w: R → W:=Function.invFun q
  have hw (v: W): q v = q (w (q v)):=(Function.invFun_eq ⟨v,rfl⟩).symm
  choose m hm using fun v => hD _ _ (hw v)
  let B:=(power U p).range
  let π:=QuotientGroup.mk' B
  let c (v: W):=π (u (q v) * N (m v))
  have same (v t: W) (h: c v = c t): ∃ y,v = t * d y:=by
    have heq: u (q v) * N (m v) / (u (q t) * N (m t)) ∈ B:=by
      apply (QuotientGroup.eq_one_iff _).mp
      exact (map_div π _ _).trans (div_eq_one.mpr h)
    have hq: q v = q t:=by
      obtain ⟨x,hx⟩:=heq
      change x^p = _ at hx
      have he' :=congrArg b hx
      rw [map_pow,he,map_div,map_mul,map_mul,hu,hu,hN,hN,mul_one,mul_one] at he'
      exact div_eq_one.mp he'.symm
    rw [hq,mul_div_mul_left_eq_div,← map_div] at heq
    obtain ⟨y,hy⟩:=hk _ heq
    refine ⟨y,?_⟩
    rw [hy,map_div,hm,hm,hq]
    rw [div_div_div_cancel_right,mul_div_cancel]
  refine ⟨Function.invFun c,fun v => ⟨c v,?_⟩⟩
  exact same _ _ (Function.invFun_eq ⟨v,rfl⟩).symm

theorem norm_bound [Group.FG W] [Group.FG U] [hp: Fact p.Prime]
    (σ: W →* W) (D: M →* W) (N: M →* U)
    (q: W → R) (b: U →* R) (hb: Function.Surjective b) (he: ∀ r: R,r ^ p = 1)
    (hN: ∀ x: M,b (N x) = 1)
    (hD: ∀ v w,q v = q w → ∃ m,D m = v / w)
    (hk: ∀ m: M,N m ∈ (power U p).range → ∃ v,diff σ v = D m)
    (hn: ∀ x: W,∏ i ∈ Finset.range p,σ^[i] x = 1) :
    p ^ rank W * Nat.card (power W p).ker ≤
      (p ^ rank U * Nat.card (power U p).ker) ^ (p-1):=by
  let: Finite (U ⧸ (power U p).range):=CommGroup.finite_modPow p
  obtain ⟨f,hf⟩:=encode_difference _ D N q b hb he hN hD hk
  rw [← cardinal U hp.out.pos]
  exact size_bound σ hn f hf

end RamificationRank

/- # A rank obstruction for cyclic extensions of prime order -/

namespace RamificationRank

variable {p: ℕ} [hp: Fact p.Prime] {M U R: Type}
    [CommGroup M] [CommGroup U] [CommGroup R]

theorem rank_conflict [Group.FG M] [Group.FG U]
    (e: U →* M) (he: Function.Injective e) (N: M →* U)
    (hne: ∀ a,N (e a) = a^p) (hr: rank M + 1 = p * (rank U + 1))
    (hu: Nat.card (power U p).ker = p) (hm: Finite (power M p).ker)
    (h: p ^ rank N.ker * Nat.card (power N.ker p).ker ≤
      (p ^ rank U * Nat.card (power U p).ker) ^ (p-1)): False:=by
  have hr' :=rank_add N
  rw [rank_full N.range hp.out.pos (fun a => ⟨e a,hne a⟩)] at hr'
  have hk: rank N.ker = (rank U+1)*(p-1):=by
    rw [Nat.mul_sub,Nat.mul_one,mul_comm (rank U+1) p]
    omega
  have hl: p ≤ Nat.card (power N.ker p).ker:=by
    let t: (power N.ker p).ker → (power M p).ker:=fun a =>
      ⟨a.val.val,congrArg Subtype.val (show a.val ^ p = 1 from a.property)⟩
    have ht: Function.Injective t:=fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y: (power M p).ker => y.val) h))
    let: Finite (power N.ker p).ker:=Finite.of_injective _ ht
    let u: (power U p).ker → (power N.ker p).ker:=fun a =>
      ⟨⟨e a.val,(hne _).trans a.property⟩,Subtype.ext (show (e a.val)^p = 1 by
        rw [← map_pow,show a.val ^ p = 1 from a.property,map_one])⟩
    exact hu.ge.trans (Nat.card_le_card_of_injective u fun a b h =>
      Subtype.ext (he (congrArg (fun x: (power N.ker p).ker => x.val.val) h)))
  rw [hu,← pow_succ,← pow_mul,← hk] at h
  exact (lt_mul_of_one_lt_right (pow_pos hp.out.pos _) (hp.out.one_lt.trans_le hl)).not_ge h

theorem impossible [Group.FG M] [Group.FG U]
    (e: U →* M) (he: Function.Injective e) (N: M →* U)
    (hne: ∀ a,N (e a) = a^p) (hr: rank M + 1 = p * (rank U + 1))
    (hu: Nat.card (power U p).ker = p) (hm: Finite (power M p).ker)
    (σ: M →* M) (hσ: ∀ a,σ (e a) = e a) (hN: ∀ a,N (σ a) = N a)
    (hprod: ∀ a,∏ i ∈ Finset.range p,σ^[i] a = e (N a))
    (q: N.ker → R) (b: U →* R) (hb: Function.Surjective b) (he' : ∀ r: R,r ^ p = 1)
    (hn: ∀ x: M,b (N x) = 1)
    (hd: ∀ v w,q v = q w → ∃ m,σ m / m = v.val / w.val): False:=by
  let S: N.ker →* N.ker:=(σ.comp N.ker.subtype).codRestrict N.ker
    (fun v => (hN v).trans v.property)
  let D: M →* N.ker:=(diff σ).codRestrict N.ker (fun m => by
    show N (σ m / m) = 1
    rw [map_div,hN,div_eq_one.mpr rfl])
  let: Group.FG N.ker:=Subgroup.fg_of_commGroup_fg _
  refine rank_conflict e he N hne hr hu hm (norm_bound S D N q b hb he' hn ?_ ?_ ?_)
  · intro v w h
    obtain ⟨m,h⟩:=hd v w h
    exact ⟨m,Subtype.ext h⟩
  · rintro m ⟨a,ha⟩
    let v: N.ker:=⟨m/e a,by rw [MonoidHom.mem_ker,map_div,hne,← show a^p = N m from ha,div_eq_one.mpr rfl]⟩
    refine ⟨v,Subtype.ext ?_⟩
    show σ (m/e a) / (m/e a) = σ m / m
    rw [map_div,hσ,div_div_div_cancel_right]
  · intro x
    have hh: Function.Semiconj N.ker.subtype S σ:=fun _ => rfl
    apply N.ker.subtype_injective
    rw [map_prod,map_one]
    exact (Finset.prod_congr rfl fun i _ => hh.iterate_right i x).trans
      (by rw [hprod,show N (N.ker.subtype x) = 1 from x.property,map_one])

end RamificationRank

/- # Primes,valuations and S-units in a Galois tower -/

namespace TameUnits
open NumberField IsDedekindDomain

variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L]

noncomputable abbrev up (K L: Type) [Field K] [Field L] [Algebra K L]:=
  Units.map (algebraMap K L).toMonoidHom

omit [NumberField K] [NumberField L] in
theorem up_injective: Function.Injective (up K L):=fun _ _ h =>
  Units.ext ((algebraMap K L).injective (congrArg Units.val h))

abbrev below (K: Type) [Field K] [NumberField K] [Algebra K L] (w: PrimeOf L):=
  w.under (𝓞 K)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8454bdd54eb083edd07c94bd8ae70cd02144513f/proofs/OeisA217785.conjecture_4.R1.H1.R1.H2.lean#L557-L569 (via LTS Wiki)
theorem over_of_eq (w: PrimeOf L) (v: PrimeOf K) (h: below K w = v) :
    w.asIdeal.LiesOver v.asIdeal:=h ▸ (inferInstance: w.asIdeal.LiesOver (w.asIdeal.under (𝓞 K)))

noncomputable def aboveEquiv (L: Type) [Field L] [NumberField L] [Algebra K L] (v: PrimeOf K) :
    {w: PrimeOf L // below K w = v} ≃ v.asIdeal.primesOver (𝓞 L) where
  toFun w:=⟨w.val.asIdeal,w.val.isPrime,over_of_eq w.val v w.property⟩
  invFun Q:=⟨⟨Q.val,Q.prop.1,Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.prop⟩,by
    let: Q.val.LiesOver v.asIdeal:=Q.prop.2
    exact HeightOneSpectrum.ext (Q.val.over_def v.asIdeal).symm⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem exists_over (L: Type) [Field L] [NumberField L] [Algebra K L] (v: PrimeOf K) :
    ∃ w: PrimeOf L,below K w = v:=by
  obtain ⟨P,hP,h⟩:=Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) v.asIdeal
  exact ⟨_,((aboveEquiv L v).symm ⟨P,inferInstanceAs P.IsPrime,h⟩).property⟩

theorem ord_up (w: PrimeOf L) (x: Kˣ) :
    ord w (up K L x) = (w.asIdeal.ramificationIdx (𝓞 K): ℤ) * ord (below K w) x:=by
  let v:=below K w
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ rfl
  have he:=v.valuation_liesOver L w (x: K)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at he
  have he' : w.valuationOfNeZero (up K L x) =
      (v.valuationOfNeZero x) ^ w.asIdeal.ramificationIdx (𝓞 K):=by
    rw [← WithZero.coe_inj,WithZero.coe_pow,HeightOneSpectrum.valuationOfNeZero_eq,
      HeightOneSpectrum.valuationOfNeZero_eq]
    exact he.symm
  rw [ord,he',toAdd_pow,Int.nsmul_eq_mul,← mul_neg]
  rfl

theorem up_mem_iff (S: Set (PrimeOf K)) (x: Kˣ) :
    up K L x ∈ ((below (L:=L) K) ⁻¹' S).unit L ↔ x ∈ S.unit K:=by
  rw [ord_criterion,ord_criterion]
  constructor
  · intro h v hv
    obtain ⟨w,rfl⟩:=exists_over L v
    have hl:=h w hv
    rw [ord_up] at hl
    exact (mul_eq_zero.mp hl).resolve_left
      (Int.natCast_ne_zero.mpr (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne')
  · intro h w hw
    rw [ord_up,h _ hw,mul_zero]

end TameUnits

/- # Transporting valuations and finiteness sets by Galois automorphisms -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

noncomputable abbrev onUnits (g: Gal(L/K)):=Units.map g.toRingEquiv.toMonoidHom

omit [NumberField K] in
theorem int_val_over (g: Gal(L/K)) {v w: PrimeOf L}
    (he: g • v.asIdeal = w.asIdeal) (a: 𝓞 L) :
    w.intValuation (g • a) = v.intValuation a:=by
  have h (n: ℕ): w.intValuation (g • a) ≤ WithZero.exp (-(n: ℤ)) ↔
      v.intValuation a ≤ WithZero.exp (-(n: ℤ)):=by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
      HeightOneSpectrum.intValuation_le_pow_iff_mem,← he,← smul_pow',Ideal.smul_mem_pointwise_smul_iff]
  by_cases h0: a = 0
  · rw [h0,smul_zero,map_zero,map_zero]
  have h1: g • a ≠ 0:=fun h => h0 (by simpa using congrArg (fun x => g⁻¹ • x) h)
  apply le_antisymm
  · rw [v.intValuation_eq_exp_neg_multiplicity h0,h]
    exact le_of_eq (v.intValuation_eq_exp_neg_multiplicity h0)
  · rw [w.intValuation_eq_exp_neg_multiplicity h1,← h]
    exact le_of_eq (w.intValuation_eq_exp_neg_multiplicity h1)

omit [NumberField K] in
theorem ord_over (g: Gal(L/K)) {v w: PrimeOf L}
    (he: g • v.asIdeal = w.asIdeal) (x: Lˣ): ord w (onUnits g x) = ord v x:=by
  have h: w.valuationOfNeZero (onUnits g x) = v.valuationOfNeZero x:=by
    rw [← WithZero.coe_inj,HeightOneSpectrum.valuationOfNeZero_eq,HeightOneSpectrum.valuationOfNeZero_eq]
    change w.valuation L (g (x: L)) = _
    obtain ⟨a,b,_,he'⟩:=IsFractionRing.div_surjective (𝓞 L) (x: L)
    rw [← he',map_div₀,map_div₀,map_div₀]
    change w.valuation L (algebraMap (𝓞 L) L (g • a)) / w.valuation L (algebraMap (𝓞 L) L (g • b)) = _
    simp only [HeightOneSpectrum.valuation_of_algebraMap,int_val_over g he]
  rw [ord,h]
  rfl

variable [IsGalois K L]

theorem shift_over (g: Gal(L/K)) (w: PrimeOf L) :
    ∃ v: PrimeOf L,below K v = below K w ∧ g • v.asIdeal = w.asIdeal:=by
  let e:=aboveEquiv L (below K w)
  let: w.asIdeal.LiesOver (below K w).asIdeal:=over_of_eq _ _ rfl
  let t: (below K w).asIdeal.primesOver (𝓞 L):=⟨g⁻¹ • w.asIdeal,inferInstance,inferInstance⟩
  let v:=e.symm t
  refine ⟨v.val,v.property,?_⟩
  have hh: v.val.asIdeal = g⁻¹ • w.asIdeal:=rfl
  rw [hh,smul_inv_smul]

theorem conjugate_over {v w: PrimeOf L} (h: below K v = below K w) :
    ∃ g: Gal(L/K),g • v.asIdeal = w.asIdeal:=by
  let: v.asIdeal.LiesOver (below K w).asIdeal:=over_of_eq _ _ h
  let: w.asIdeal.LiesOver (below K w).asIdeal:=over_of_eq _ _ rfl
  exact Ideal.exists_smul_eq_of_isGaloisGroup (below K w).asIdeal _ _ Gal(L/K)

theorem act_mem (g: Gal(L/K)) {S: Set (PrimeOf K)} {x: Lˣ}
    (h: x ∈ (below (L:=L) K ⁻¹' S).unit L) :
    onUnits g x ∈ (below (L:=L) K ⁻¹' S).unit L:=by
  refine ord_criterion.mpr ?_
  intro w hw
  obtain ⟨v,hv,he⟩:=shift_over g w
  rw [ord_over g he]
  exact ord_criterion.mp h v (by change below K v ∉ S; rw [hv]; exact hw)

end TameUnits

/- # S-unit ranks when every exceptional place splits -/

namespace TameUnits
open NumberField IsDedekindDomain InfinitePlace RamificationRank
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev aboveSet (L: Type) [Field L] [NumberField L] [Algebra K L] (S: Set (PrimeOf K)):=
  (below (L:=L) K) ⁻¹' S

noncomputable def aboveSigma (L: Type) [Field L] [NumberField L] [Algebra K L]
    (S: Set (PrimeOf K)) :
    (Σ v: S,{w: PrimeOf L // below K w = v.val}) ≃ aboveSet L S:=
  Equiv.sigmaSubtypeFiberEquivSubtype (below (L:=L) K) (q:=(· ∈ S)) (fun _ => Iff.rfl)

theorem above_finite (L: Type) [Field L] [NumberField L] [Algebra K L]
    (S: Set (PrimeOf K)) [Finite S]: Finite (aboveSet L S):=by
  have ht (v: S): Finite {w: PrimeOf L // below K w = v.val}:=by
    let: Finite (v.val.asIdeal.primesOver (𝓞 L)):=
      (IsDedekindDomain.primesOver_finite v.val.asIdeal (𝓞 L)).to_subtype
    exact Finite.of_equiv _ (aboveEquiv _ _).symm
  exact Finite.of_equiv _ (aboveSigma L S)

variable [IsGalois K L] {S: Set (PrimeOf K)}

theorem above_card [Fintype S] [Fintype (aboveSet L S)]
    (hs: S ⊆ SunRelativeDensity.splitPrimes K L) :
    Fintype.card (aboveSet L S) = Fintype.card S * Module.finrank K L:=by
  classical
  let (v: S): Fintype {w: PrimeOf L // below K w = v.val}:=
    Fintype.ofEquiv _ (aboveEquiv L v.val).symm
  rw [← Fintype.card_congr (aboveSigma L S),Fintype.card_sigma]
  have h (v: S): Fintype.card {w: PrimeOf L // below K w = v.val} = Module.finrank K L:=by
    obtain ⟨h₁,h₂⟩:=hs v.property
    rw [← Nat.card_eq_fintype_card,Nat.card_congr (aboveEquiv L v.val),Nat.card_coe_set_eq,
      ← SunRelativeDensity.fundamental K L v.val,h₁,h₂,one_mul,mul_one]
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem double_rank [IsTotallyComplex K] [Fintype S] :
    2*(rank (S.unit K) + 1) = 2 * Fintype.card S + Module.finrank ℚ K:=by
  rw [rank_units,NumberField.Units.rank,IsTotallyComplex.finrank,
    card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyComplex.nrRealPlaces_eq_zero,zero_add]
  have ht: 0 < Fintype.card (InfinitePlace K):=Fintype.card_pos
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyComplex.nrRealPlaces_eq_zero] at ht
  omega

theorem split_rank [IsTotallyComplex K] [Fintype S] [Fintype (aboveSet L S)]
    (hs: S ⊆ SunRelativeDensity.splitPrimes K L) :
    rank ((aboveSet L S).unit L) + 1 = Module.finrank K L * (rank (S.unit K) + 1):=by
  let: IsTotallyComplex L:=isTotallyComplex_of_algebra K L
  apply Nat.eq_of_mul_eq_mul_left (by decide: 0 < 2)
  rw [double_rank,mul_left_comm,double_rank,above_card hs,
    ← Module.finrank_mul_finrank ℚ K L]
  ring

end TameUnits

/- # Norm and conjugation on the S-unit groups -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (S: Set (PrimeOf K))

noncomputable abbrev normUnits (K: Type) [Field K] [Algebra K L]: Lˣ →* Kˣ:=
  Units.map (Algebra.norm K: L →* K)

theorem norm_up (x: Lˣ) :
    up K L (normUnits K x) = ∏ g: Gal(L/K),onUnits g x:=by
  apply Units.ext
  rw [Units.coe_prod]
  exact Algebra.norm_eq_prod_automorphisms (K:=K) (x: L)

theorem norm_mem (x: (aboveSet L S).unit L): normUnits K x.val ∈ S.unit K:=by
  rw [← up_mem_iff (L:=L),norm_up]
  exact ((aboveSet L S).unit L).prod_mem (fun g _ => act_mem g x.property)

noncomputable def descend (L: Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (aboveSet L S).unit L →* S.unit K:=
  ((normUnits K).comp ((aboveSet L S).unit L).subtype).codRestrict _ (norm_mem S (L:=L))

noncomputable def ascend (L: Type) [Field L] [NumberField L] [Algebra K L] :
    S.unit K →* (aboveSet L S).unit L:=
  ((up K L).comp (S.unit K).subtype).codRestrict _
    (fun a => (up_mem_iff S _).mpr a.property)

noncomputable def turn (g: Gal(L/K)): (aboveSet L S).unit L →* (aboveSet L S).unit L:=
  ((onUnits g).comp ((aboveSet L S).unit L).subtype).codRestrict _ (fun a => act_mem g a.property)

omit [IsGalois K L] in
theorem ascend_inj: Function.Injective (ascend S L):=
  fun _ _ h => Subtype.ext (up_injective (K:=K) (L:=L) (congrArg Subtype.val h))

theorem descend_ascend (x: S.unit K) :
    descend S L (ascend S L x) = x ^ Module.finrank K L:=
  Subtype.ext (Units.ext (Algebra.norm_algebraMap (S:=L) (x.val: K)))

theorem turn_ascend (g: Gal(L/K)) (x: S.unit K): turn S g (ascend S L x) = ascend S L x:=
  Subtype.ext (Units.ext (g.commutes (x.val: K)))

theorem descend_turn (g: Gal(L/K)) (x: (aboveSet L S).unit L) :
    descend S L (turn S g x) = descend S L x:=
  Subtype.ext (Units.ext (Algebra.norm_eq_of_algEquiv g (x.val: L)))

theorem turn_iterate (g: Gal(L/K)) (x: (aboveSet L S).unit L) (n: ℕ) :
    ((turn S g)^[n] x).val = onUnits (g^n) x.val:=by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    change onUnits g ((turn S g)^[n] x).val = _
    rw [ih]
    rfl

theorem turn_product {g: Gal(L/K)} (hg: ∀ x,x ∈ Subgroup.zpowers g)
    (x: (aboveSet L S).unit L) :
    ∏ i ∈ Finset.range (Module.finrank K L),(turn S g)^[i] x =
      ascend S L (descend S L x):=by
  classical
  have ho:=orderOf_eq_card_of_forall_mem_zpowers hg
  rw [IsGalois.card_aut_eq_finrank] at ho
  apply Subtype.ext
  change ((aboveSet L S).unit L).subtype _ = up K L (normUnits K x.val)
  rw [map_prod,norm_up,← ho]
  apply Finset.prod_bij (fun i _ => g^i)
  · exact fun _ _ => Finset.mem_univ _
  · exact fun _ hi _ hj => pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro a _
    obtain ⟨i,hi,e⟩:=Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hg a))
    exact ⟨i,hi,e⟩
  · exact fun i _ => turn_iterate S g x i

end TameUnits

/- # Constructing principal divisors with prescribed coefficients outside S -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K]

@[simp] theorem ord_one (v: PrimeOf K): ord v 1 = 0:=by simp [ord]

theorem ord_div (v: PrimeOf K) (a b: Kˣ): ord v (a/b) = ord v a - ord v b:=by
  simp [ord,sub_eq_add_neg,add_comm]

theorem ord_prod (v: PrimeOf K) {ι: Type} (s: Finset ι) (f: ι → Kˣ) :
    ord v (∏ i ∈ s,f i) = ∑ i ∈ s,ord v (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha,ord_mul,ih,Finset.sum_insert ha]

theorem PrincipalOutside.prescribe {S: Set (PrimeOf K)} (hs: PrincipalOutside S)
    (a: PrimeOf K → ℤ) (hf: {v | a v ≠ 0}.Finite) :
    ∃ z: Kˣ,∀ v ∉ S,ord v z = a v:=by
  classical
  have hh (v: PrimeOf K): ∃ x: Kˣ,∀ w ∉ S,ord w x = if w = v then 1 else 0:=by
    by_cases hv: v ∈ S
    · exact ⟨1,fun w hw => by rw [ord_one,if_neg (show w ≠ v by rintro rfl; contradiction)]⟩
    obtain ⟨x,hx,he⟩:=hs _ hv
    refine ⟨x,fun w hw => ?_⟩
    split
    · subst w; exact hx
    · exact he w hw (by assumption)
  choose x hx using hh
  refine ⟨∏ v ∈ hf.toFinset,x v ^ a v,fun w hw => ?_⟩
  rw [ord_prod,Finset.sum_eq_single w]
  · rw [ord_zpow,hx _ w hw,if_pos rfl,mul_one]
  · intro v _ h
    rw [ord_zpow,hx _ w hw,if_neg (Ne.symm h),mul_zero]
  · intro h
    have hh: a w = 0:=by simpa using h
    rw [hh,zpow_zero,ord_one]

end TameUnits

/- # Descent of invariant divisors outside the ramification set -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {S: Set (PrimeOf K)}
    {g: Gal(L/K)} (hg: ∀ x,x ∈ Subgroup.zpowers g)

include hg in
theorem ord_eq_above {y: Lˣ} (h: onUnits g y/y ∈ (aboveSet L S).unit L)
    {v w: PrimeOf L} (hw: below K w ∉ S) (he: below K v = below K w): ord v y = ord w y:=by
  classical
  have hpow (n: ℕ): onUnits (g ^ n) y / y ∈ (aboveSet L S).unit L:=by
    induction n with
    | zero =>
      rw [pow_zero,show onUnits (1: Gal(L/K)) y = y from rfl,div_eq_one.mpr rfl]
      exact Subgroup.one_mem _
    | succ n ih =>
      have ht:=Subgroup.mul_mem _ (act_mem g ih) h
      rw [map_div,div_mul_div_cancel] at ht
      rw [pow_succ']
      exact ht
  obtain ⟨σ,hσ⟩:=conjugate_over he
  obtain ⟨n,_,rfl⟩:=Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hg σ))
  have ht:=ord_criterion.mp (hpow n) w hw
  rw [ord_div,ord_over _ hσ,sub_eq_zero] at ht
  exact ht

omit hg in
theorem ram_idx {w: PrimeOf L} {v: PrimeOf K} (h: below K w = v) :
    w.asIdeal.ramificationIdx (𝓞 K) = v.asIdeal.ramificationIdxIn (𝓞 L):=by
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ h
  exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ _ Gal(L/K)).symm

omit hg in
theorem ram_dvd (v: PrimeOf K) :
    v.asIdeal.ramificationIdxIn (𝓞 L) ∣ Module.finrank K L:=by
  rw [← SunRelativeDensity.fundamental K L v]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

include hg in
theorem descent (hs: PrincipalOutside S) {y: Lˣ}
    (hy: onUnits g y/y ∈ (aboveSet L S).unit L)
    (f: PrimeOf K → PrimeOf L) (hf: ∀ v,below K (f v) = v)
    (hd: ∀ v ∉ S,(v.asIdeal.ramificationIdxIn (𝓞 L): ℤ) ∣ ord (f v) y) :
    ∃ m: (aboveSet L S).unit L,onUnits g m.val / m.val = onUnits g y / y:=by
  let a (v: PrimeOf K):=(ord (f v) y) / (v.asIdeal.ramificationIdxIn (𝓞 L): ℤ)
  have hi: Function.Injective f:=Function.LeftInverse.injective (g:=below K) hf
  have ha: {v | a v ≠ 0}.Finite:=by
    refine ((ord_support y).preimage hi.injOn).subset ?_
    intro v hv h
    exact hv (by unfold a; rw [h,Int.zero_ediv])
  obtain ⟨z,hz⟩:=hs.prescribe a ha
  have hm: y / up K L z ∈ (aboveSet L S).unit L:=by
    refine ord_criterion.mpr fun w hw => ?_
    rw [ord_div,sub_eq_zero,ord_up,hz _ hw,ram_idx (K:=K) (w:=w) rfl]
    exact (ord_eq_above hg hy hw (hf _)).symm.trans (Int.mul_ediv_cancel_of_dvd (hd _ hw)).symm
  refine ⟨⟨_,hm⟩,?_⟩
  change onUnits g (y / up K L z) / (y / up K L z) = _
  rw [map_div,show onUnits g (up K L z) = up K L z from Units.ext (g.commutes _),
    div_div_div_cancel_right]

end TameUnits

/- # Torsion and power classes of S-units -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] (S: Set (PrimeOf K))
variable {p: ℕ} [NeZero p]

theorem mem_of_pow_mem {x: Kˣ} (h: x ^ p ∈ S.unit K): x ∈ S.unit K:=by
  refine ord_criterion.mpr fun v hv => ?_
  have he:=ord_criterion.mp h _ hv
  rw [ord_pow] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne _))

def rootsToSUnits (x: rootsOfUnity p K): (power (S.unit K) p).ker:=
  ⟨⟨x.val,mem_of_pow_mem S (p:=p) (x.property ▸ (Subgroup.one_mem _))⟩,
    Subtype.ext (show x.val ^ p = 1 from x.property)⟩

def rootsEquiv (p: ℕ) [NeZero p] :
    rootsOfUnity p K ≃ (power (S.unit K) p).ker where
  toFun:=rootsToSUnits S
  invFun x:=⟨x.val.val,congrArg Subtype.val (show x.val^p = 1 from x.property)⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem torsion {ζ: K} (hz: IsPrimitiveRoot ζ p) :
    Nat.card (power (S.unit K) p).ker = p:=
  (Nat.card_congr (rootsEquiv S p)).symm.trans hz.card_rootsOfUnity

theorem fg (S: Set (PrimeOf K)) [Finite S]: Group.FG (S.unit K):=by
  let: Group.FG (𝓞 K)ˣ:=Group.fg_of_module_finite_int inferInstance
  exact fg_sUnit K S (Set.toFinite S)

theorem power_size [Finite S] {ζ: K} (hz: IsPrimitiveRoot ζ p) :
    Nat.card (S.unit K ⧸ (power (S.unit K) p).range) = p ^ (rank (S.unit K) + 1):=by
  let:=fg S
  rw [cardinal _ (NeZero.pos p),torsion S hz,pow_succ]

end TameUnits

/- # Bounding the first cohomology of S-units with ramified valuations -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {S R: Set (PrimeOf K)}
    {g: Gal(L/K)} (hg: ∀ x,x ∈ Subgroup.zpowers g)

include hg in
theorem norm_one_diff (u: (descend S L).ker) :
    ∃ y: Lˣ,onUnits g y / y = u.val.val:=by
  let: IsCyclic Gal(L/K):=⟨g,hg⟩
  have hu: Algebra.norm K (u.val.val: L) = 1:=
    congrArg (fun v: S.unit K => (v.val: K)) (show descend S L u.val = 1 from u.property)
  obtain ⟨y,hy⟩:=groupCohomology.exists_div_of_norm_eq_one hg hu
  refine ⟨y⁻¹,?_⟩
  rw [map_inv,inv_div_inv]
  apply Units.ext
  rw [Units.val_div_eq_div_val]
  exact hy

abbrev Vectors (p: ℕ) (ι: Type):=ι → Multiplicative (ZMod p)

include hg in
theorem valuation_code (hs: PrincipalOutside S)
    {p: ℕ} [hp: Fact p.Prime] (he: Module.finrank K L = p)
    (hr: ∀ v ∉ S,v.asIdeal.ramificationIdxIn (𝓞 L) = p → v ∈ R) :
    ∃ q: (descend S L).ker → Vectors p R,
      ∀ v w,q v = q w → ∃ m,turn S g m / m = v.val / w.val:=by
  choose f hf using exists_over (K:=K) L
  choose z hz using norm_one_diff (S:=S) hg
  refine ⟨fun u v => Multiplicative.ofAdd (ord (f v.val) (z u): ZMod p),?_⟩
  intro v w h
  have hy: onUnits g (z v / z w) / (z v / z w) = v.val.val / w.val.val:=by
    rw [map_div,← hz v,← hz w]
    exact div_div_div_comm _ _ _ _
  have hm: onUnits g (z v / z w) / (z v / z w) ∈ (aboveSet L S).unit L:=
    hy ▸ Subgroup.div_mem _ v.val.property w.val.property
  have hd (t: PrimeOf K) (ht: t ∉ S) :
      (t.asIdeal.ramificationIdxIn (𝓞 L): ℤ) ∣ ord (f t) (z v / z w):=by
    rcases (Nat.dvd_prime hp.out).mp ((ram_dvd (L:=L) t).trans he.dvd) with e|e
    · rw [e,Nat.cast_one]; exact one_dvd _
    have hq: (ord (f t) (z v): ZMod p) = (ord (f t) (z w): ZMod p):=
      congrFun h ⟨t,hr t ht e⟩
    rw [e,ord_div,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hq,sub_self]
  obtain ⟨m,hm⟩:=descent hg hs hm f hf hd
  exact ⟨m,Subtype.ext (hm.trans hy)⟩

end TameUnits

/- # A constraint on ramification of a cyclic extension -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {S R: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime]

theorem vector_pow (ι: Type) (r: Vectors p ι): r^p = 1:=by
  funext i
  rw [Pi.pow_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

theorem no_surjection [IsTotallyComplex K] [Finite S] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (hs: PrincipalOutside S) (hS: S ⊆ SunRelativeDensity.splitPrimes K L)
    (he: Module.finrank K L = p)
    (hr: ∀ v ∉ S,v.asIdeal.ramificationIdxIn (𝓞 L) = p → v ∈ R)
    (b: S.unit K →* Vectors p R) (hn: ∀ x,b (descend S L x) = 1) :
    ¬ Function.Surjective b:=by
  classical
  intro hb
  let: Fintype S:=Fintype.ofFinite _
  let: Finite (aboveSet L S):=above_finite L S
  let: Fintype (aboveSet L S):=Fintype.ofFinite _
  let: Group.FG (S.unit K):=fg S
  let: Group.FG ((aboveSet L S).unit L):=fg _
  let: IsCyclic Gal(L/K):=isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K L).trans he)
  obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=Gal(L/K))
  obtain ⟨q,hq⟩:=valuation_code hg hs he hr
  apply impossible (ascend S L) (ascend_inj S) (descend S L)
    (by rw [← he]; exact descend_ascend S) (by rw [← he]; exact split_rank hS)
    (torsion S hz) (Finite.of_equiv _ (rootsEquiv _ _))
    (turn S g) (turn_ascend S g) (descend_turn S g)
    (by rw [← he]; exact turn_product S hg) q b hb (vector_pow _) hn hq

theorem exists_ramified [IsTotallyComplex K] [Finite S] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (hs: PrincipalOutside S) (hS: S ⊆ SunRelativeDensity.splitPrimes K L)
    (he: Module.finrank K L = p) :
    ∃ v ∉ S,v.asIdeal.ramificationIdxIn (𝓞 L) = p:=by
  by_contra! h
  apply no_surjection (R:=∅) hz hs hS he (fun v hv e => False.elim (h v hv e)) 1 (fun _ => rfl)
  intro x
  exact ⟨1,funext fun i => False.elim i.property⟩

end TameUnits

/- # A quantitative estimate for the nearest root of unity -/

namespace TameUnits
open Polynomial Finset
variable {K: Type} [Field K] {p: ℕ} [NeZero p] {ζ: K}
variable (v: Valuation K (WithZero (Multiplicative ℤ)))

theorem pow_val_one {x: K} (hx: v (x^p) = 1): v x = 1:=by
  rw [map_pow] at hx
  exact (pow_eq_one_iff_of_nonneg (zero_le) (NeZero.ne _)).mp hx

theorem root_val_one {x: K} (hx: x ^ p = 1): v x = 1:=
  pow_val_one v (p:=p) (by rw [hx,map_one])

theorem root_derivative [DecidableEq K] (hz: IsPrimitiveRoot ζ p)
    {a: K} (ha: a ∈ nthRootsFinset p (1: K)) :
    v (p: K) = ∏ b ∈ (nthRootsFinset p (1: K)).erase a,v (a-b):=by
  have hd:=congrArg (fun f: K[X] => eval a (derivative f))
    (X_pow_sub_one_eq_prod (NeZero.pos p) hz)
  rw [← Finset.mul_prod_erase _ _ ha] at hd
  simp only [derivative_sub,derivative_X_pow,derivative_one,sub_zero,eval_mul,eval_C,
    eval_pow,eval_X,derivative_mul,derivative_X,derivative_C,one_mul,eval_add,eval_sub,
    sub_self,zero_mul,add_zero,eval_prod] at hd
  have ht:=congrArg v hd
  rw [map_mul,map_pow,root_val_one v ((mem_nthRootsFinset (NeZero.pos p) _).mp ha),one_pow,
    mul_one,map_prod] at ht
  exact ht

theorem root_separation (hz: IsPrimitiveRoot ζ p)
    {a b: K} (ha: a ^ p = 1) (hb: b ^ p = 1) (hne: b ≠ a) :
    v (p: K) ≤ v (a-b):=by
  classical
  let s:=(nthRootsFinset p (1: K)).erase a
  have ha' :=(mem_nthRootsFinset (NeZero.pos p) _).mpr ha
  have hb' : b ∈ s:=mem_erase.mpr ⟨hne,(mem_nthRootsFinset (NeZero.pos p) _).mpr hb⟩
  rw [root_derivative v hz ha',← Finset.mul_prod_erase _ _ hb']
  refine mul_le_of_le_one_right (zero_le) (Finset.prod_le_one (fun _ _ => zero_le) ?_)
  intro c hc
  have hc' :=(mem_nthRootsFinset (NeZero.pos p) _).mp (mem_of_mem_erase (mem_of_mem_erase hc))
  exact v.map_sub_le (root_val_one v ha).le (root_val_one v hc').le

theorem closest_root (hz: IsPrimitiveRoot ζ p) (x: K) :
    ∃ a: K,a ^ p = 1 ∧ v (x-a) * v (p: K) ≤ v (x ^ p - 1):=by
  classical
  obtain ⟨a,ha,hm⟩:=Finset.exists_min_image (nthRootsFinset p (1: K)) (fun a => v (x-a))
    ⟨ζ,hz.mem_nthRootsFinset (NeZero.pos _)⟩
  have he:=congrArg (eval x) (X_pow_sub_one_eq_prod (NeZero.pos p) hz)
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_prod,eval_C] at he
  refine ⟨a,(mem_nthRootsFinset (NeZero.pos p) _).mp ha,?_⟩
  rw [he,map_prod,← Finset.mul_prod_erase _ _ ha,root_derivative v hz ha]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => zero_le) ?_) (zero_le)
  intro b hb
  have hd: a-b = (x-b) - (x-a):=by ring
  rw [hd]
  exact v.map_sub_le le_rfl (hm _ (mem_of_mem_erase hb))

end TameUnits

/- # Decomposition and inertia on locally integral elements -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {v: PrimeOf K} {w: PrimeOf L}

omit [IsGalois K L] in
theorem val_over (h: below K w = v) (x: K) :
    w.valuation L (algebraMap K L x) =
      v.valuation K x ^ w.asIdeal.ramificationIdx (𝓞 K):=by
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ h
  have he:=v.valuation_liesOver L w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at he
  exact he.symm

omit [NumberField K] [IsGalois K L] in
theorem val_galois (g: Gal(L/K)) {w' : PrimeOf L} (h: g • w.asIdeal = w'.asIdeal) (x: L) :
    w'.valuation L (g x) = w.valuation L x:=by
  obtain ⟨a,b,_,he⟩:=IsFractionRing.div_surjective (𝓞 L) x
  rw [← he,map_div₀,map_div₀,map_div₀]
  change w'.valuation L (algebraMap (𝓞 L) L (g • a)) / w'.valuation L (algebraMap (𝓞 L) L (g • b)) = _
  simp only [HeightOneSpectrum.valuation_of_algebraMap,int_val_over g h]

omit [NumberField K] [IsGalois K L] in
theorem val_inertia {g: Gal(L/K)} (hg: g ∈ w.asIdeal.inertia Gal(L/K)) {x: L}
    (h: w.valuation L x ≤ 1): w.valuation L (g x-x) < 1:=by
  have ht: g • w.asIdeal = w.asIdeal:=(w.asIdeal.inertia_le_stabilizer hg: g ∈ _)
  obtain ⟨a,ha⟩:=w.exists_valuation_sub_lt_of_integer h 1
  rw [Units.val_one] at ha
  have hm:=val_galois g ht (algebraMap (𝓞 L) L a - x)
  rw [map_sub] at hm
  have hh:=(w.valuation_lt_one_iff_mem (K:=L) (g • a - a)).mpr (hg a)
  have hh' : w.valuation L (g (algebraMap (𝓞 L) L a) - algebraMap (𝓞 L) L a) < 1:=hh
  rw [show g x - x = (g (algebraMap (𝓞 L) L a) - algebraMap (𝓞 L) L a) -
      ((g (algebraMap (𝓞 L) L a) - g x) - (algebraMap (𝓞 L) L a - x)) by ring]
  exact (w.valuation L).map_sub_lt hh' ((w.valuation L).map_sub_lt (hm.trans_lt ha) ha)

theorem stabilizer_card (h: below K w = v) :
    Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) =
      v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L):=by
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ h
  let: Field (𝓞 K ⧸ v.asIdeal):=Ideal.Quotient.field _
  exact Ideal.card_stabilizer_eq v.asIdeal w.asIdeal

theorem inertia_card (h: below K w = v) :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = v.asIdeal.ramificationIdxIn (𝓞 L):=by
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ h
  let: Field (𝓞 K ⧸ v.asIdeal):=Ideal.Quotient.field _
  exact Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal

theorem prime_group {p: ℕ} [hp: Fact p.Prime] (he: Module.finrank K L = p)
    (G: Subgroup Gal(L/K)) (h: Nat.card G ≠ 1): G = ⊤ :=by
  have hc:=(IsGalois.card_aut_eq_finrank K L).trans he
  apply Subgroup.eq_top_of_card_eq
  exact ((Nat.dvd_prime hp.out).mp (G.card_subgroup_dvd_card.trans hc.dvd)).resolve_left h |>.trans hc.symm

end TameUnits

/- # Splitting and unramifiedness in Kummer extensions -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {v: PrimeOf K} {w: PrimeOf L}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    {x: K} {y: L} (hy: y^p = algebraMap K L x)

theorem val_nat_le_one (v: PrimeOf K) (n: ℕ): v.valuation K (n: K) ≤ 1:=by
  have h:=v.valuation_le_one (K:=K) (n: 𝓞 K)
  simpa using h

omit [NumberField K] [IsGalois K L] in
include hz hy in
theorem small_rotation (g: Gal(L/K)) (hu: w.valuation L y = 1)
    (hg: w.valuation L (g y-y) < w.valuation L (p: L)): g y = y:=by
  have hn: y ≠ 0:=by intro h; simp [h] at hu
  have hc: (g y/y)^p = 1:=by
    rw [div_pow,← map_pow,hy,g.commutes,div_self (hy ▸ pow_ne_zero _ hn)]
  by_contra h
  have hne: g y / y ≠ 1:=mt (div_eq_one_iff_eq hn).mp h
  have hd:=root_separation (w.valuation L) (hz.map_of_injective (algebraMap K L).injective)
    (one_pow _) hc hne
  rw [Valuation.map_sub_swap,← div_self hn,← sub_div,map_div₀,hu,div_one] at hd
  exact hg.not_ge hd

include hz hy in
theorem unit_unramified (he: Module.finrank K L = p) (h: y ∉ Set.range (algebraMap K L))
    (hu: v.valuation K x = 1) (hv: v.valuation K (p: K) = 1) :
    v.asIdeal.ramificationIdxIn (𝓞 L) = 1:=by
  obtain ⟨w,hw⟩:=exists_over L v
  by_contra hn
  have ht:=prime_group he _ (show Nat.card (w.asIdeal.inertia Gal(L/K)) ≠ 1 by
    rw [inertia_card hw]; exact hn)
  have hy' : w.valuation L y = 1:=pow_val_one _ (p:=p) (by rw [hy,val_over hw,hu,one_pow])
  apply h
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun g =>
    small_rotation hz hy g hy' ?_
  rw [← map_natCast (algebraMap K L) p,val_over hw,hv,one_pow]
  exact val_inertia (show g ∈ w.asIdeal.inertia Gal(L/K) by rw [ht]; trivial) hy'.le

omit [IsGalois K L] in
include hz hy in
theorem near_one_fixed (hw: below K w = v)
    (hu: v.valuation K (x - 1) < v.valuation K (p: K)^2)
    {g: Gal(L/K)} (hg: g • w.asIdeal = w.asIdeal): g y = y:=by
  have hlt: w.valuation L (y^p - 1) < w.valuation L (p: L)^2:=by
    rw [hy,← map_one (algebraMap K L),← map_sub,← map_natCast (algebraMap K L) p,
      val_over hw,val_over hw,← pow_mul,mul_comm,pow_mul]
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne').mpr hu
  have hy' : w.valuation L y = 1:=by
    apply pow_val_one _ (p:=p)
    have h1:=hlt.trans_le (pow_le_one₀ zero_le (val_nat_le_one _ _))
    exact ((w.valuation L).map_eq_of_sub_lt (by rw [map_one]; exact h1)).trans (map_one _)
  have hz' :=hz.map_of_injective (algebraMap K L).injective
  obtain ⟨a,ha,hc⟩:=closest_root (w.valuation L) hz' y
  have hd: w.valuation L (y-a) < w.valuation L (p: L):=by
    rw [sq] at hlt
    exact lt_of_mul_lt_mul_right (hc.trans_lt hlt) zero_le
  obtain ⟨i,_,rfl⟩:=hz'.eq_pow_of_pow_eq_one ha
  refine small_rotation hz hy g hy' ?_
  have hm:=(val_galois g hg _).trans_lt hd
  rw [map_sub,map_pow,g.commutes] at hm
  simpa only [sub_sub_sub_cancel_right] using (w.valuation L).map_sub_lt hm hd

include hz hy in
theorem near_one_split (he: Module.finrank K L = p) (h: y ∉ Set.range (algebraMap K L))
    (hu: v.valuation K (x - 1) < v.valuation K (p: K) ^ 2) :
    v ∈ SunRelativeDensity.splitPrimes K L:=by
  obtain ⟨w,hw⟩:=exists_over L v
  by_contra hn
  have ht:=prime_group he (MulAction.stabilizer Gal(L/K) w.asIdeal) (by
    rw [stabilizer_card hw]
    exact fun ht => hn ⟨Nat.eq_one_of_mul_eq_one_right ht,Nat.eq_one_of_mul_eq_one_left ht⟩)
  apply h
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun g =>
    near_one_fixed hz hy hw hu ?_
  exact show g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal by rw [ht]; trivial

end TameUnits

/- # Residue classes to any finite precision -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K]

noncomputable abbrev radius (n: ℕ):=WithZero.exp (-(n: ℤ))

theorem radius_add (n m: ℕ): radius (n+m) = radius n * radius m:=by
  rw [radius,Nat.cast_add,neg_add,WithZero.exp_add]

theorem lt_radius (n: ℕ) (x: WithZero (Multiplicative ℤ)) :
    x < radius n ↔ x ≤ radius (n+1):=by
  rw [← WithZero.lt_mul_exp_iff_le (show radius (n+1) ≠ 0 from WithZero.exp_ne_zero)]
  have h: radius (n+1) * WithZero.exp (1: ℤ) = radius n:=by
    rw [radius,← WithZero.exp_add,show -((↑(n+1: ℕ): ℤ)) + 1 = -(n: ℤ) by omega]
  rw [h]

abbrev Residues (v: PrimeOf K) (n: ℕ):=𝓞 K ⧸ v.asIdeal ^ n

variable (v: PrimeOf K) (n: ℕ)

theorem finite_residues: Finite (Residues v n):=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.prime.ne_zero)

theorem card_residues: Nat.card (Residues v n) = Ideal.absNorm v.asIdeal ^ n:=by
  rw [← map_pow,Ideal.absNorm_apply]; rfl

theorem near_integer (x: K): ∃ a: 𝓞 K,v.valuation K x ≤ 1 →
    v.valuation K (algebraMap (𝓞 K) K a - x) ≤ radius n:=by
  by_cases h: v.valuation K x ≤ 1
  · obtain ⟨a,ha⟩:=v.exists_valuation_sub_lt_of_integer h
      (Units.mk0 (radius n) WithZero.exp_ne_zero)
    exact ⟨a,fun _ => ha.le⟩
  · exact ⟨0,fun h' => False.elim (h h')⟩

noncomputable def digits (x: K): Residues v n:=
  Ideal.Quotient.mk _ (near_integer v n x).choose

theorem close_iff_digits {x y: K} (hx: v.valuation K x ≤ 1) (hy: v.valuation K y ≤ 1) :
    digits v n x = digits v n y ↔ v.valuation K (x-y) ≤ radius n:=by
  let a:=(near_integer v n x).choose
  let b:=(near_integer v n y).choose
  let f:=algebraMap (𝓞 K) K
  have ha: v.valuation K (f a-x) ≤ radius n:=(near_integer v n x).choose_spec hx
  have hb: v.valuation K (f b-y) ≤ radius n:=(near_integer v n y).choose_spec hy
  have hd:=(v.valuation K).map_sub_le ha hb
  rw [show (f a-x)-(f b-y) = (f a-f b)-(x-y) by ring] at hd
  change Ideal.Quotient.mk (v.asIdeal^n) a = Ideal.Quotient.mk _ b ↔ _
  rw [Ideal.Quotient.eq,← v.intValuation_le_pow_iff_mem,← v.valuation_of_algebraMap (K:=K)]
  change v.valuation K (f (a-b)) ≤ radius n ↔ _
  rw [map_sub]
  constructor
  · intro h
    simpa only [sub_sub_cancel] using (v.valuation K).map_sub_le h hd
  · intro h
    simpa only [sub_add_cancel] using (v.valuation K).map_add_le hd h

end TameUnits

/- # Local principal units and local power conditions -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] (v: PrimeOf K) (n: ℕ)

theorem radius_le_one: radius n ≤ 1:=by
  rw [radius,← WithZero.exp_zero (M:=ℤ),WithZero.exp_le_exp]; omega

theorem val_near {x: K} (hx: v.valuation K (x-1) < radius n): v.valuation K x = 1:=
  ((v.valuation K).map_eq_of_sub_lt (by rw [map_one]; exact hx.trans_le (radius_le_one n))).trans (map_one _)

theorem val_div_one (x y: Kˣ) (hy: v.valuation K (y: K) = 1) :
    v.valuation K ((↑(x/y): K)-1) = v.valuation K ((x: K)-y):=by
  rw [Units.val_div_eq_div_val,← div_self y.ne_zero,← sub_div,map_div₀,hy,div_one]

def oneNear: Subgroup Kˣ:=
  Subgroup.ofDiv {x | v.valuation K ((x: K)-1) < radius n}
    ⟨1,by simp [radius]⟩
    (by
      intro x hx y hy
      change v.valuation K ((↑(x * y⁻¹): K)-1) < radius n
      rw [← div_eq_mul_inv,val_div_one v x y (val_near v n hy)]
      simpa only [sub_sub_sub_cancel_right] using (v.valuation K).map_sub_lt
        (show v.valuation K ((x: K)-1) < radius n from hx)
        (show v.valuation K ((y: K)-1) < radius n from hy))

theorem oneNear_iff (x: Kˣ) :
    x ∈ oneNear v n ↔ v.valuation K ((x: K)-1) < radius n:=Iff.rfl

noncomputable abbrev atUnit:=v.valuationOfNeZero (K:=K) |>.ker

theorem atUnit_iff (x: Kˣ): x ∈ atUnit v ↔ v.valuation K (x: K) = 1:=by
  rw [← ord_zero_iff,ord,neg_eq_zero]
  rfl

theorem near_le_unit: oneNear v n ≤ atUnit v:=
  fun _ h => (atUnit_iff _ _).mpr (val_near v n h)

noncomputable abbrev shortQuot:=atUnit v ⧸ (oneNear v n).subgroupOf (atUnit v)

theorem short_eq (x y: atUnit v) :
    (x: shortQuot v n) = y ↔ v.valuation K ((x.val: K)-y.val) < radius n:=by
  rw [QuotientGroup.eq_iff_div_mem]
  change x.val/y.val ∈ oneNear v n ↔ _
  rw [oneNear_iff,val_div_one v x.val y.val ((atUnit_iff _ _).mp y.property)]

theorem short_finite: Finite (shortQuot v n):=by
  let: Finite (Residues v (n+1)):=finite_residues _ _
  choose f hf using (fun z: shortQuot v n => QuotientGroup.mk_surjective z)
  refine Finite.of_injective (fun z => digits v (n+1) ((f z).val: K)) ?_
  intro x y h
  rw [← hf x,← hf y,short_eq,lt_radius]
  exact (close_iff_digits _ _ ((atUnit_iff _ _).mp (f x).property).le
    ((atUnit_iff _ _).mp (f y).property).le).mp h

noncomputable def depth:=multiplicity v.asIdeal (Ideal.span {(n: 𝓞 K)})

theorem val_depth [NeZero n]: v.valuation K (n: K) = radius (depth v n):=by
  have h:=v.intValuation_eq_exp_neg_multiplicity (show (n: 𝓞 K) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [← v.valuation_of_algebraMap (K:=K)] at h
  simpa only [map_natCast,radius,depth] using h

noncomputable def localPowers:=(power Kˣ n).range ⊔ oneNear v (depth v n + depth v n)

theorem local_iff [NeZero n] (x: Kˣ) :
    x ∈ localPowers v n ↔ ∃ y: Kˣ,v.valuation K ((↑(x/y^n): K)-1) < v.valuation K (n: K)^2:=by
  rw [sq,val_depth,← radius_add,localPowers,Subgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,z,hz,rfl⟩
    exact ⟨y,by change (y^n*z)/y^n ∈ oneNear v _; rw [mul_div_cancel_left]; exact hz⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,⟨y,rfl⟩,_,hy,mul_div_cancel _ _⟩

end TameUnits

/- # Bounding torsion in finite congruence groups -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank Polynomial
variable {K: Type} [Field K] [NumberField K] (v: PrimeOf K)
    {p: ℕ} [NeZero p] {ζ: K} (hz: IsPrimitiveRoot ζ p)

theorem finite_power_index (A: Type) [CommGroup A] [Finite A] (n: ℕ) :
    Nat.card (A ⧸ (power A n).range) = Nat.card (power A n).ker:=by
  let f:=power A n
  have h:=f.ker.index_mul_card
  rw [Subgroup.index_ker,mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (f.range.index_mul_card.trans h.symm)

theorem exists_scalar (n: ℕ): ∃ d: K,v.valuation K d = radius n:=by
  obtain ⟨π,hπ⟩:=v.valuation_exists_uniformizer K
  refine ⟨π^n,?_⟩
  rw [map_pow,hπ,← WithZero.exp_nsmul,Int.nsmul_eq_mul,mul_neg,mul_one]

include hz in
theorem code_local {n: ℕ} (hn: n = depth v p) {d: K} (hd: v.valuation K d = radius (n+1))
    (a: (power (shortQuot v (n+n)) p).ker) :
    ∃ (x: atUnit v) (b: nthRootsFinset p (1: K)) (y: K),
      (x: shortQuot v (n+n)) = a.val ∧ (x.val: K) = b.val + d*y ∧ v.valuation K y ≤ 1:=by
  obtain ⟨x,hx⟩:=QuotientGroup.mk_surjective a.val
  have hxp: (x.val)^p ∈ oneNear v (n+n):=by
    have hq: ((x^p: atUnit v): shortQuot v (n+n)) = 1:=by
      rw [QuotientGroup.mk_pow,hx]; exact a.property
    exact (QuotientGroup.eq_one_iff (N:=(oneNear v (n+n)).subgroupOf (atUnit v)) (x^p)).mp hq
  rw [oneNear_iff,Units.val_pow_eq_pow_val,radius_add] at hxp
  obtain ⟨b,hb,hh⟩:=closest_root (v.valuation K) hz (x.val: K)
  rw [val_depth,← hn] at hh
  have hc:=(lt_radius n _).mp (lt_of_mul_lt_mul_right (hh.trans_lt hxp) zero_le)
  have hne: d ≠ 0:=fun e => WithZero.exp_ne_zero (hd.symm.trans (by rw [e,map_zero]))
  refine ⟨x,⟨b,(mem_nthRootsFinset (NeZero.pos p) _).mpr hb⟩,((x.val: K)-b)/d,hx,?_,?_⟩
  · rw [mul_div_cancel₀ _ hne]; exact (add_sub_cancel _ _).symm
  · rw [map_div₀,hd]
    exact (div_le_one₀ WithZero.exp_pos).mpr hc

include hz in
theorem local_torsion_bound {n: ℕ} (hn: n = depth v p) :
    Nat.card (power (shortQuot v (n+n)) p).ker ≤ p * Ideal.absNorm v.asIdeal ^ n:=by
  classical
  obtain ⟨d,hd⟩:=exists_scalar v (n+1)
  choose x b y hx he hy using code_local v hz hn hd
  let: Finite (Residues v n):=finite_residues _ _
  let f:=fun a => (b a,digits v n (y a))
  have hf: Function.Injective f:=by
    intro a c h
    have hb: b a = b c:=congrArg Prod.fst h
    have hh:=(close_iff_digits v n (hy a) (hy c)).mp (congrArg Prod.snd h)
    apply Subtype.ext
    rw [← hx,← hx,short_eq,lt_radius,he,he,hb,add_sub_add_left_eq_sub,← mul_sub,map_mul,hd,
      show n + n + 1 = n + 1 + n by omega,radius_add (n+1)]
    exact mul_le_mul_of_nonneg_left hh zero_le
  have hc:=Nat.card_le_card_of_injective _ hf
  rw [Nat.card_prod,card_residues,Nat.card_eq_fintype_card (α:=↥(nthRootsFinset p (1: K))),Fintype.card_coe,hz.card_nthRootsFinset] at hc
  exact hc

end TameUnits

/- # An aggregate bound for the primes dividing the exponent -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] (S: Set (PrimeOf K))
    (p: ℕ) [NeZero p]

theorem norm_depth [Fintype S] :
    (∏ v: S,Ideal.absNorm v.val.asIdeal ^ depth v.val p) ≤ p ^ Module.finrank ℚ K:=by
  have hh: (∏ v: S,v.val.asIdeal ^ depth v.val p) ∣ Ideal.span {(p: 𝓞 K)}:=by
    apply Fintype.prod_dvd_of_coprime
    · exact fun a b h => a.val.isCoprime_pow_of_ne b.val (mt Subtype.ext h) _ _
    · exact fun _ => pow_multiplicity_dvd _ _
  have hd:=map_dvd Ideal.absNorm hh
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,map_prod] at hd
  simp only [map_pow] at hd
  exact Nat.le_of_dvd (pow_pos (NeZero.pos p) _) hd

def Wild: Set (PrimeOf K):={v | v.valuation K (p: K) ≠ 1}

theorem wild_finite (K: Type) [Field K] [NumberField K]: (Wild (K:=K) p).Finite:=by
  let x:=Units.mk0 (p: K) (Nat.cast_ne_zero.mpr (NeZero.ne p))
  exact (ord_support x).subset fun v h e => h ((ord_zero_iff v _).mp e)

end TameUnits

/- # The size of the local power quotient -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] (v: PrimeOf K)
    (p: ℕ) [NeZero p]

abbrev LocalClass:=Kˣ ⧸ localPowers v p

omit [NeZero p] in
theorem local_pow (x: LocalClass v p): x ^ p = 1:=by
  obtain ⟨a,rfl⟩:=QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact (le_sup_left: (power Kˣ p).range ≤ localPowers v p) ⟨a,rfl⟩

theorem uniformizer: ∃ u: Kˣ,ord v u = 1:=by
  obtain ⟨π,hπ⟩:=v.valuation_exists_uniformizer K
  let u:=Units.mk0 π (show π ≠ 0 by intro h; rw [h,map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm)
  refine ⟨u,?_⟩
  have h:=v.valuationOfNeZero_eq u
  rw [show (u: K) = π from rfl,hπ] at h
  exact neg_eq_iff_eq_neg.mpr (WithZero.coe_inj.mp h)

abbrev SmallQuot:=shortQuot v (depth v p + depth v p)
abbrev SmallClasses:=SmallQuot v p ⧸ (power (SmallQuot v p) p).range

omit [NeZero p] in
theorem factor_powers {A B: Type} [CommGroup A] [CommGroup B] (g: A →* B)
    (h: (power A p).range ≤ g.ker): ∃ f: (A ⧸ (power A p).range) →* B,∀ a: A,f a = g a:=
  ⟨QuotientGroup.lift _ g h,fun _ => rfl⟩

omit [NeZero p] in
theorem double_quot {A B: Type} [CommGroup A] [CommGroup B] (N: Subgroup A)
    (h: A →* B) (hh: N ≤ h.ker) (hp: ∀ b: B,b^p = 1) :
    ∃ f: ((A ⧸ N) ⧸ (power (A ⧸ N) p).range) →* B,∀ x: A,
      f ((x: A ⧸ N): (A ⧸ N) ⧸ (power (A ⧸ N) p).range) = h x:=by
  let g: (A ⧸ N) →* B:=QuotientGroup.lift N h hh
  have hg: (power (A ⧸ N) p).range ≤ g.ker:=by
    rintro _ ⟨a,rfl⟩
    change g (a^p) = 1
    rw [map_pow,hp]
  obtain ⟨f,hf⟩:=factor_powers p (A:=A ⧸ N) g hg
  exact ⟨f,fun x => hf x⟩

theorem power_cover {G: Type} [CommGroup G] (V H N: Subgroup G) (hn: N ≤ H)
    (hp: ∀ x: G ⧸ H,x^p = 1) (u: G) (hu: ∀ x: G,∃ a: ℤ,x/u^a ∈ V) :
    ∃ f: ZMod p × ((V ⧸ N.subgroupOf V) ⧸ (power (V ⧸ N.subgroupOf V) p).range) → (G ⧸ H),
    Function.Surjective f:=by
  let h: V →* (G ⧸ H):=(QuotientGroup.mk' H).comp V.subtype
  have hh: N.subgroupOf V ≤ h.ker:=fun x hx => (QuotientGroup.eq_one_iff x.val).mpr (hn hx)
  obtain ⟨g,hg⟩:=double_quot p (N.subgroupOf V) h hh hp
  let π: G ⧸ H:=u
  refine ⟨fun t => π ^ t.1.val * g t.2,?_⟩
  intro z
  obtain ⟨x,rfl⟩:=QuotientGroup.mk_surjective z
  obtain ⟨a,hm⟩:=hu x
  let y: V:=⟨_,hm⟩
  have hpow: π ^ (a: ZMod p).val = π ^ a:=by
    have hd: (p: ℤ) ∣ ((a: ZMod p).val: ℤ)-a:=by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
    obtain ⟨k,hk⟩:=hd
    have he: ((a: ZMod p).val: ℤ) = a + p*k:=by omega
    rw [← zpow_natCast,he,zpow_add,zpow_mul π (p: ℤ) k,zpow_natCast,hp,one_zpow,mul_one]
  refine ⟨(a,((y: V ⧸ N.subgroupOf V): _)),?_⟩
  dsimp only
  rw [hg,hpow]
  change (u: G ⧸ H)^a * ((x/u^a: G): G ⧸ H) = _
  rw [← QuotientGroup.mk_zpow,← QuotientGroup.mk_mul,mul_div_cancel]

theorem localCover: ∃ f: ZMod p × SmallClasses v p → LocalClass v p,
    Function.Surjective f:=by
  obtain ⟨u,hu⟩:=uniformizer v
  exact power_cover p (atUnit v) (localPowers v p) (oneNear v (depth v p + depth v p))
    le_sup_right (local_pow v p) u fun x => ⟨ord v x,by
      rw [atUnit_iff,← ord_zero_iff,ord_div,ord_zpow,hu,mul_one,sub_self]⟩

theorem local_finite: Finite (LocalClass v p):=by
  let: Finite (SmallQuot v p):=short_finite _ _
  obtain ⟨_,hf⟩:=localCover v p
  exact Finite.of_surjective _ hf

theorem local_bound {ζ: K} (hz: IsPrimitiveRoot ζ p) :
    Nat.card (LocalClass v p) ≤ p^2 * Ideal.absNorm v.asIdeal ^ depth v p:=by
  let: Finite (SmallQuot v p):=short_finite _ _
  obtain ⟨_,hf⟩:=localCover v p
  have h:=Nat.card_le_card_of_surjective _ hf
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=ZMod p),ZMod.card,SmallClasses,
    finite_power_index] at h
  rw [sq,mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ (local_torsion_bound v hz rfl))

end TameUnits

/- # A bound for all local conditions at a finite set of primes -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] (S: Set (PrimeOf K)) (p: ℕ)

def Profiles:=∀ v: S,LocalClass v.val p

noncomputable instance: CommGroup (Profiles S p):=by unfold Profiles; infer_instance

noncomputable def profile: Kˣ →* Profiles S p:=
  { toFun x:=fun v: S => (x: LocalClass v.val p)
    map_one' :=rfl
    map_mul' _ _:=rfl }

noncomputable def unitProfile: S.unit K →* Profiles S p:=
  (profile S p).comp (S.unit K).subtype

noncomputable def unitImage: Subgroup (Profiles S p):=(unitProfile S p).range
abbrev Deficit:=Profiles S p ⧸ unitImage S p

theorem profile_zero (x: Kˣ) :
    profile S p x = 1 ↔ ∀ v ∈ S,x ∈ localPowers v p:=by
  constructor
  · exact fun h v hv => (QuotientGroup.eq_one_iff _).mp (congrFun h ⟨v,hv⟩)
  · exact fun h => funext fun v => (QuotientGroup.eq_one_iff _).mpr (h _ v.property)

theorem profiles_pow (x: Profiles S p): x^p = 1:=
  funext fun i => local_pow i.val p (x i)

theorem deficit_pow (x: Deficit S p): x^p = 1:=by
  obtain ⟨a,rfl⟩:=QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow,profiles_pow,QuotientGroup.mk_one]

variable [NeZero p] [Finite S]

theorem profiles_finite: Finite (Profiles S p):=by
  let (v: S): Finite (LocalClass v.val p):=local_finite _ _
  unfold Profiles
  infer_instance

theorem deficit_finite: Finite (Deficit S p):=by
  let:=profiles_finite S p
  unfold Deficit
  infer_instance

theorem profiles_card [IsTotallyComplex K] {ζ: K} (hz: IsPrimitiveRoot ζ p) :
    Nat.card (Profiles S p) ≤ p ^ (2*(rank (S.unit K) + 1)):=by
  let: Fintype S:=Fintype.ofFinite _
  rw [double_rank,Profiles,Nat.card_pi,pow_add,pow_mul]
  refine (Finset.prod_le_prod' (fun i _ => local_bound i.val p hz)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  exact Nat.mul_le_mul_left _ (norm_depth S p)

theorem deficit_card [IsTotallyComplex K] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (h: (unitProfile S p).ker = (power (S.unit K) p).range) :
    Nat.card (Deficit S p) ≤ p ^ (rank (S.unit K) + 1):=by
  have hc:=(unitImage S p).index_mul_card
  unfold unitImage at hc
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (unitProfile S p)).toEquiv,h,power_size S hz] at hc
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (NeZero.pos p) (rank (S.unit K)+1))
  rw [← pow_add,← two_mul]
  exact hc.le.trans (profiles_card S p hz)

end TameUnits

/- # Kummer extensions with controlled splitting at S -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank Polynomial
variable {K: Type} [Field K] [NumberField K]
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    {x: Kˣ} (hx: x ∉ (power Kˣ p).range)

omit [NumberField K] in
include hx in
theorem not_pow (b: K): b ^ p ≠ (x: K):=by
  intro h
  have hb: b ≠ 0:=by
    intro h0
    apply x.ne_zero
    rw [← h,h0,zero_pow hp.out.ne_zero]
  exact hx ⟨Units.mk0 b hb,Units.ext h⟩

variable {L: Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {y: L} (hy: y ^ p = algebraMap K L (x: K))

omit [NumberField K] [NumberField L] [IsGalois K L] in
include hx hy in
theorem not_scalar: y ∉ Set.range (algebraMap K L):=by
  rintro ⟨a,rfl⟩
  exact not_pow hx a ((algebraMap K L).injective (by rw [map_pow,hy]))

include hx hy hz in
theorem local_split (he: Module.finrank K L = p) {v: PrimeOf K} (hv: x ∈ localPowers v p) :
    v ∈ SunRelativeDensity.splitPrimes K L:=by
  obtain ⟨z,hz'⟩:=(local_iff v p x).mp hv
  have he' : (y / algebraMap K L (z: K)) ^ p = algebraMap K L (↑(x/z^p): K):=by
    rw [div_pow,hy,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,map_div₀,map_pow]
  have hxp: x / z^p ∉ (power Kˣ p).range:=by
    intro h
    apply hx
    exact (div_mul_cancel x (z^p)) ▸ (power Kˣ p).range.mul_mem h ⟨z,rfl⟩
  exact near_one_split hz he' he (not_scalar hxp he') hz'

include hx hz in
theorem controlled_kummer {S: Set (PrimeOf K)} (hw: Wild p ⊆ S) (hs: profile S p x = 1) :
    ∃ (L: Type) (_: Field L) (_: NumberField L) (_: Algebra K L) (_: IsGalois K L),
      Module.finrank K L = p ∧ S ⊆ SunRelativeDensity.splitPrimes K L ∧
      ∀ v ∉ S,v.asIdeal.ramificationIdxIn (𝓞 L) = p → ord v x ≠ 0:=by
  let f:=X^p - C (x: K)
  let E:=f.SplittingField
  have ht: (primitiveRoots p K).Nonempty:=⟨ζ,(mem_primitiveRoots hp.out.pos).mpr hz⟩
  have hf:=X_pow_sub_C_irreducible_of_prime hp.out (not_pow hx)
  let: IsGalois K E:=isGalois_of_isSplittingField_X_pow_sub_C ht hf E
  let: NumberField E:=NumberField.of_module_finite K E
  have he:=finrank_of_isSplittingField_X_pow_sub_C ht hf E
  have hroot:=rootOfSplitsXPowSubC_pow (n:=p) (x: K) E
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,he,?_,?_⟩
  · exact fun _ hv => local_split hz hx hroot he ((profile_zero _ _ _).mp hs _ hv)
  intro v hv hr ho
  have hnv: v.valuation K (p: K) = 1:=by by_contra h; exact hv (hw h)
  exact hp.out.ne_one (hr.symm.trans (unit_unramified hz hroot he (not_scalar hx hroot)
    ((ord_zero_iff _ _).mp ho) hnv))

end TameUnits

/- # Comparing S-units and local conditions -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] [IsTotallyComplex K] {S: Set (PrimeOf K)}
    [Finite S] {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (hs: PrincipalOutside S) (hw: Wild p ⊆ S)

include hz hs hw in
theorem unit_kernel :
    (unitProfile S p).ker = (power (S.unit K) p).range:=by
  ext a
  constructor
  · intro h
    have ha: a.val ∈ (power Kˣ p).range:=by
      by_contra hx
      obtain ⟨L,_,_,_,_,he,hS,hr⟩:=controlled_kummer hz hx hw h
      obtain ⟨v,hv,he'⟩:=exists_ramified hz hs hS he
      exact hr v hv he' (ord_criterion.mp a.property v hv)
    obtain ⟨x,hx⟩:=ha
    have hm: x^p ∈ S.unit K:=(show x^p = a.val from hx) ▸ a.property
    exact ⟨⟨x,mem_of_pow_mem S hm⟩,Subtype.ext hx⟩
  · rintro ⟨x,rfl⟩
    rw [MonoidHom.mem_ker]
    change unitProfile S p (x^p) = _
    rw [map_pow,profiles_pow]

include hz hs hw in
theorem local_rank :
    Nat.card (Deficit S p) ≤ Nat.card (S.unit K ⧸ (power (S.unit K) p).range):=by
  rw [power_size _ hz]
  exact deficit_card S p hz (unit_kernel hz hs hw)

omit [IsTotallyComplex K] [Finite S] in
theorem deficit_criterion (S: Set (PrimeOf K)) (p: ℕ) (x: Kˣ) :
    (profile S p x: Deficit S p) = 1 ↔ ∃ a: S.unit K,profile S p (x/a.val) = 1:=by
  rw [QuotientGroup.eq_one_iff]
  change (∃ a,unitProfile S p a = profile S p x) ↔ _
  simp only [map_div,div_eq_one]
  exact exists_congr fun _ => eq_comm

end TameUnits

/- # Approximating by the base field at primes of residue degree one -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {w: PrimeOf L} {v: PrimeOf K}

theorem residue_approx (hw: below K w = v) (hd: w.asIdeal.inertiaDeg (𝓞 K) = 1)
    (a: 𝓞 L): ∃ b: 𝓞 K,a - algebraMap (𝓞 K) (𝓞 L) b ∈ w.asIdeal:=by
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ hw
  let: Field (𝓞 K ⧸ v.asIdeal):=Ideal.Quotient.field _
  let: Finite (𝓞 L ⧸ w.asIdeal):=Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let: Algebra (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal):=
    Ideal.Quotient.algebraQuotientOfLEComap (w.asIdeal.over_def v.asIdeal).le
  let f:=algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal)
  have hc:=Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  rw [hd,pow_one,Ideal.absNorm_apply,Ideal.absNorm_apply] at hc
  have hf: Function.Bijective f:=(Nat.bijective_iff_injective_and_card _).mpr ⟨f.injective,hc⟩
  obtain ⟨b,hb⟩:=hf.2 (Ideal.Quotient.mk w.asIdeal a)
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective b
  exact ⟨x,Ideal.Quotient.eq.mp hb.symm⟩

theorem approx_base (hw: below K w = v) (hd: w.asIdeal.inertiaDeg (𝓞 K) = 1)
    {x: L} (hx: w.valuation L x = 1) :
    ∃ b: Kˣ,w.valuation L (x - algebraMap K L (b: K)) < 1 ∧ v.valuation K (b: K) = 1:=by
  obtain ⟨a,ha⟩:=w.exists_valuation_sub_lt_of_integer hx.le 1
  obtain ⟨b,hb⟩:=residue_approx hw hd a
  have h:=(w.valuation_lt_one_iff_mem (K:=L) _).mpr hb
  change w.valuation L (algebraMap (𝓞 L) L (a - algebraMap (𝓞 K) (𝓞 L) b)) < 1 at h
  rw [map_sub,← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 K) K L] at h
  rw [Units.val_one] at ha
  have hlt:=(w.valuation L).map_sub_lt h ha
  rw [sub_sub_sub_cancel_left] at hlt
  have he:=(w.valuation L).map_eq_of_sub_lt
    (show w.valuation L (algebraMap K L (b: K) - x) < w.valuation L x by
      rw [hx,Valuation.map_sub_swap]; exact hlt)
  rw [hx,val_over hw] at he
  have he' :=(pow_eq_one_iff_of_nonneg zero_le (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne').mp he
  have hb' : (b: K) ≠ 0:=by intro h; simp [h] at he'
  exact ⟨Units.mk0 b hb',hlt,he'⟩

end TameUnits

/- # At a totally ramified prime a norm is a power modulo the prime -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] {w: PrimeOf L} {v: PrimeOf K} {p: ℕ}

theorem residue_prod {ι: Type} (f g: ι → L) (s: Finset ι)
    (hf: ∀ i,w.valuation L (f i) = 1) (hg: ∀ i,w.valuation L (g i) = 1)
    (h: ∀ i,w.valuation L (f i - g i) < 1) :
    w.valuation L (∏ i ∈ s,f i - ∏ i ∈ s,g i) < 1:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    have hfg:=h i
    have h1: w.valuation L ((f i - g i) * ∏ j ∈ s,f j) < 1:=by
      simp only [map_mul,map_prod,hf,Finset.prod_const_one,mul_one,hfg]
    have h2: w.valuation L (g i * ((∏ j ∈ s,g j) - ∏ j ∈ s,f j)) < 1:=by
      rw [map_mul,hg,one_mul,Valuation.map_sub_swap]; exact ih
    convert (w.valuation L).map_sub_lt h1 h2 using 2
    ring

theorem norm_congruent (he: Module.finrank K L = p)
    (hr: v.asIdeal.ramificationIdxIn (𝓞 L) = p)
    (hw: below K w = v) {x: Lˣ} (hx: w.valuation L (x: L) = 1) :
    ∃ b: Kˣ,v.valuation K (b: K) = 1 ∧
      v.valuation K ((normUnits K x: K) - (b: K)^p) < 1:=by
  have ht: w.asIdeal.inertia Gal(L/K) = ⊤ :=Subgroup.eq_top_of_card_eq _
    ((inertia_card hw).trans (hr.trans ((IsGalois.card_aut_eq_finrank K L).trans he).symm))
  have hs: MulAction.stabilizer Gal(L/K) w.asIdeal = ⊤ :=
    top_unique (ht ▸ w.asIdeal.inertia_le_stabilizer)
  have hd:=stabilizer_card hw
  rw [hs,Subgroup.card_top,IsGalois.card_aut_eq_finrank,he,hr] at hd
  have hf: v.asIdeal.inertiaDegIn (𝓞 L) = 1:=
    Nat.eq_of_mul_eq_mul_left (he ▸ Module.finrank_pos (R:=K) (M:=L)) (hd.symm.trans (Nat.mul_one p).symm)
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ hw
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(L/K)] at hf
  obtain ⟨b,hb,hb'⟩:=approx_base hw hf hx
  refine ⟨b,hb',?_⟩
  have h1 (g: Gal(L/K)): w.valuation L (g (x: L)) = 1:=
    (val_galois g (show g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal by rw [hs]; trivial) _).trans hx
  have h2: w.valuation L (algebraMap K L (b: K)) = 1:=by rw [val_over hw,hb',one_pow]
  have h3 (g: Gal(L/K)): w.valuation L (g (x: L)-algebraMap K L (b: K)) < 1:=by
    rw [← g.commutes (b: K),← map_sub,val_galois g
      (show g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal by rw [hs]; trivial)]
    exact hb
  have hc:=residue_prod (fun g: Gal(L/K) => g (x: L)) (fun _ => algebraMap K L (b: K))
    Finset.univ h1 (fun _ => h2) h3
  rw [← Algebra.norm_eq_prod_automorphisms (K:=K),Finset.prod_const,Finset.card_univ,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,he,← map_pow,← map_sub,val_over hw] at hc
  exact (pow_lt_pow_iff_left₀ zero_le zero_le (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne').mp
    (hc.trans_eq (one_pow _).symm)

theorem residue_local (hv: v.valuation K (p: K) = 1) [NeZero p] {x b: Kˣ}
    (hb: v.valuation K (b: K) = 1)
    (h: v.valuation K ((x: K)-(b: K)^p) < 1): x ∈ localPowers v p:=by
  rw [local_iff]
  refine ⟨b,?_⟩
  have hbp: v.valuation K (↑(b^p): K) = 1:=by rw [Units.val_pow_eq_pow_val,map_pow,hb,one_pow]
  rw [val_div_one _ _ _ hbp,Units.val_pow_eq_pow_val,hv,one_pow]
  exact h

end TameUnits

/- # The residue power character at a tame prime -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] {v: PrimeOf K}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (hv: v.valuation K (p: K) = 1)

abbrev Target (p: ℕ):=Multiplicative (ZMod p)

include hv in
theorem depth_zero: depth v p = 0:=by
  rw [val_depth,radius,← WithZero.exp_zero (M:=ℤ),WithZero.exp_inj] at hv
  omega

include hv hz in
theorem short_card :
    Nat.card (shortQuot v 0 ⧸ (power (shortQuot v 0) p).range) = p:=by
  let: Finite (shortQuot v 0):=short_finite _ _
  rw [finite_power_index]
  apply le_antisymm
  · simpa using local_torsion_bound v hz (depth_zero hv).symm
  let f: rootsOfUnity p K → atUnit v:=fun a =>
    ⟨a.val,(atUnit_iff _ _).mpr (root_val_one _ (p:=p)
      (by rw [← Units.val_pow_eq_pow_val,show a.val^p = 1 from a.property]; rfl))⟩
  let g: rootsOfUnity p K → (power (shortQuot v 0) p).ker:=fun a =>
    ⟨(f a: shortQuot v 0),by
      change (f a: shortQuot v 0)^p = 1
      rw [← QuotientGroup.mk_pow]
      exact congrArg (fun x: atUnit v => (x: shortQuot v 0))
        (show f a ^ p = 1 from Subtype.ext a.property)⟩
  have hg: Function.Injective g:=by
    intro a b h
    apply Subtype.ext
    apply Units.ext
    have he:=(short_eq v 0 (f a) (f b)).mp (congrArg Subtype.val h)
    rw [show radius 0 = 1 by simp [radius]] at he
    by_contra hn
    have hu (c: rootsOfUnity p K): (c.val: K)^p = 1:=by
      rw [← Units.val_pow_eq_pow_val,show c.val^p = 1 from c.property]; rfl
    exact he.not_ge (hv ▸ root_separation (v.valuation K) hz (hu a) (hu b) (Ne.symm hn))
  simpa only [hz.card_rootsOfUnity] using Nat.card_le_card_of_injective _ hg

include hv in
theorem short_iff (x: atUnit v) :
    (x: shortQuot v 0) ∈ (power (shortQuot v 0) p).range ↔ x.val ∈ localPowers v p:=by
  rw [localPowers,depth_zero hv,zero_add,Subgroup.mem_sup]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨y,rfl⟩:=QuotientGroup.mk_surjective b
    have h: (x: shortQuot v 0) = ((y^p: atUnit v): shortQuot v 0):=by
      rw [QuotientGroup.mk_pow]; exact hb.symm
    exact ⟨_,⟨y.val,rfl⟩,_,(QuotientGroup.eq_iff_div_mem.mp h :
      x/y^p ∈ (oneNear v 0).subgroupOf (atUnit v)),mul_div_cancel _ _⟩
  · rintro ⟨_,⟨b,rfl⟩,z,hz,he⟩
    have hb: b^p ∈ atUnit v:=by
      have h:=Subgroup.div_mem _ x.property (near_le_unit v 0 hz)
      rw [← he,mul_div_cancel_right] at h
      exact h
    have hb' : b ∈ atUnit v:=(atUnit_iff _ _).mpr (pow_val_one _ (p:=p)
      ((atUnit_iff _ _).mp hb))
    let y: atUnit v:=⟨b,hb'⟩
    refine ⟨(y: shortQuot v 0),?_⟩
    change (y: shortQuot v 0)^p = _
    rw [← QuotientGroup.mk_pow,eq_comm,QuotientGroup.eq_iff_div_mem]
    change x.val / b^p ∈ oneNear v 0
    change b^p*z = x.val at he
    rw [← he,mul_div_cancel_left]
    exact hz

def IsLog (v: PrimeOf K) (p: ℕ) (c: Kˣ →* Target p): Prop:=
  Function.Surjective c ∧ ∀ x ∈ atUnit v,c x = 1 ↔ x ∈ localPowers v p

noncomputable def normalize (π: Kˣ) (hπ: ord v π = 1): Kˣ →* atUnit v where
  toFun x:=⟨x/π^(ord v x),by rw [atUnit_iff,← ord_zero_iff,ord_div,ord_zpow,hπ,mul_one,sub_self]⟩
  map_one' :=Subtype.ext (by change 1/π^(ord v 1) = 1; simp)
  map_mul' x y:=Subtype.ext (by
    change x*y/π^(ord v (x*y)) = x/π^(ord v x) * (y/π^(ord v y))
    rw [ord_mul,zpow_add,mul_div_mul_comm])

theorem prime_char (A: Type) [CommGroup A] (hA: Nat.card (A ⧸ (power A p).range) = p) :
    ∃ f: A →* Target p,Function.Surjective f ∧ ∀ x,f x = 1 ↔ x ∈ (power A p).range:=by
  let e: (A ⧸ (power A p).range) ≃* Target p:=mulEquivOfPrimeCardEq hA (Nat.card_zmod p)
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' _),e.surjective.comp QuotientGroup.mk_surjective,?_⟩
  intro x
  change e x = 1 ↔ _
  rw [← map_one e,e.injective.eq_iff,QuotientGroup.eq_one_iff]

include hz hv in
theorem exists_log: ∃ c: Kˣ →* Target p,IsLog v p c:=by
  obtain ⟨π,hπ⟩:=uniformizer v
  obtain ⟨e,he,he'⟩:=prime_char (shortQuot v 0) (short_card hz hv)
  let f: atUnit v →* Target p:=e.comp (QuotientGroup.mk' _)
  have h (x: atUnit v): normalize π hπ x.val = x:=by
    apply Subtype.ext
    change x.val / π^(ord v x.val) = x.val
    rw [(ord_zero_iff _ _).mpr ((atUnit_iff _ _).mp x.property),zpow_zero,div_one]
  refine ⟨f.comp (normalize π hπ),?_,?_⟩
  · intro y
    obtain ⟨b,rfl⟩:=he y
    obtain ⟨x,rfl⟩:=QuotientGroup.mk_surjective b
    exact ⟨x.val,by rw [MonoidHom.comp_apply,h]; rfl⟩
  · intro x hx
    rw [MonoidHom.comp_apply,show normalize π hπ x = ⟨x,hx⟩ from h ⟨x,hx⟩]
    exact (he' (⟨x,hx⟩: atUnit v)).trans (short_iff hv _)

end TameUnits

/- # A ramification constraint on independent residue characters -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] {S R: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)

noncomputable def residueLog (v: PrimeOf K): Kˣ →* Target p:=by
  classical
  exact if h: v.valuation K (p: K) = 1 then (exists_log hz h).choose else 1

theorem log_iff {v: PrimeOf K} (hv: v.valuation K (p: K) = 1) {x: Kˣ}
    (hx: ord v x = 0): residueLog hz v x = 1 ↔ x ∈ localPowers v p:=by
  rw [residueLog,dif_pos hv]
  exact (exists_log hz hv).choose_spec.2 x ((atUnit_iff _ _).mpr ((ord_zero_iff _ _).mp hx))

noncomputable def logs (S R: Set (PrimeOf K)): S.unit K →* Vectors p R:=
  MonoidHom.pi fun v: R => (residueLog hz v.val).comp (S.unit K).subtype

theorem logs_mono {T: Set (PrimeOf K)} (h: Function.Surjective (logs hz S R)) (ht: T ⊆ R) :
    Function.Surjective (logs hz S T):=by
  classical
  intro f
  let j: T → R:=Set.inclusion ht
  obtain ⟨x,hx⟩:=h (Function.extend j f 1)
  refine ⟨x,funext fun i => ?_⟩
  exact (congrFun hx (j i)).trans (Function.Injective.extend_apply (Set.inclusion_injective ht) _ _ _)

variable [IsTotallyComplex K] [Finite S] (hs: PrincipalOutside S) (hw: Wild p ⊆ S)

include hs hw in
theorem no_independent_support (h: Function.Surjective (logs hz S R)) {x: Kˣ}
    (hx: profile S p x = 1) (hr: ∀ v ∉ S,ord v x ≠ 0 → v ∈ R) :
    x ∈ (power Kˣ p).range:=by
  by_contra hn
  obtain ⟨L,_,_,_,_,he,hS,hR⟩:=controlled_kummer hz hn hw hx
  let T:={v: PrimeOf K | v ∉ S ∧ v.asIdeal.ramificationIdxIn (𝓞 L) = p}
  have ht: T ⊆ R:=fun v hv => hr v hv.1 (hR _ hv.1 hv.2)
  refine no_surjection (R:=T) hz hs hS he (fun _ hv e => ⟨hv,e⟩) (logs hz S T) ?_ (logs_mono hz h ht)
  intro a
  funext v
  obtain ⟨w,hv⟩:=exists_over L v.val
  have hw' : v.val.valuation K (p: K) = 1:=by by_contra e; exact v.property.1 (hw e)
  apply (log_iff hz hw' (ord_criterion.mp (descend S L a).property _ v.property.1)).mpr
  have ha: w.valuation L (a.val: L) = 1:=(ord_zero_iff _ _).mp
    (ord_criterion.mp a.property w (by change below K w ∉ S; rw [hv]; exact v.property.1))
  obtain ⟨b,hb,hc⟩:=norm_congruent he v.property.2 hv ha
  exact residue_local hw' hb hc

end TameUnits

/- # Ideal generators and the local classes of primes outside S -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] {S R: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (hs: PrincipalOutside S) (hw: Wild p ⊆ S)

noncomputable def classMap (S: Set (PrimeOf K)) (p: ℕ): Kˣ →* Deficit S p:=
  (QuotientGroup.mk' (unitImage S p)).comp (profile S p)

noncomputable def generatorAt (S: Set (PrimeOf K)) (v: PrimeOf K): Kˣ:=by
  classical
  exact if h: PrincipalOutside S ∧ v ∉ S then (h.1 v h.2).choose else 1

noncomputable def primeClass (S: Set (PrimeOf K)) (p: ℕ) (v: PrimeOf K): Deficit S p:=
  classMap S p (generatorAt S v)

noncomputable def primeLog (S: Set (PrimeOf K)) (v: PrimeOf K): S.unit K →* Target p:=
  (residueLog hz v).comp (S.unit K).subtype

include hs in
theorem gen_valuation {v: PrimeOf K} (hv: v ∉ S) :
    ord v (generatorAt S v) = 1 ∧ ∀ w ∉ S,w ≠ v → ord w (generatorAt S v) = 0:=by
  rw [generatorAt,dif_pos (show PrincipalOutside S ∧ v ∉ S from ⟨hs,hv⟩)]
  exact (hs v hv).choose_spec

omit hp in
theorem class_of_unit {x: Kˣ} (hx: x ∈ S.unit K): classMap S p x = 1:=
  (deficit_criterion _ _ _).mpr ⟨⟨x,hx⟩,by change profile S p (x/x) = 1; rw [div_eq_one.mpr rfl,map_one]⟩

omit hp in
theorem class_congr {x y: Kˣ} (h: ∀ v ∉ S,ord v x = ord v y) :
    classMap S p x = classMap S p y:=by
  rw [← div_eq_one,← map_div]
  exact class_of_unit (ord_criterion.mpr fun v hv => by rw [ord_div,h _ hv,sub_self])

variable [IsTotallyComplex K] [Finite S]

include hs hw in
theorem ord_divisible {x: Kˣ} (h: Function.Surjective (logs hz S R))
    (hx: classMap S p x = 1) (hr: ∀ v ∉ S,ord v x ≠ 0 → v ∈ R) :
    ∀ v ∉ S,(p: ℤ) ∣ ord v x:=by
  obtain ⟨a,ha⟩:=(deficit_criterion S p x).mp hx
  have hor (v: PrimeOf K) (hv: v ∉ S): ord v (x/a.val) = ord v x:=by
    rw [ord_div,ord_criterion.mp a.property _ hv,sub_zero]
  obtain ⟨y,hy⟩:=no_independent_support hz hs hw h ha fun v hv hne =>
    hr _ hv ((hor v hv) ▸ hne)
  intro v hv
  rw [← hor v hv,← show y^p = x/a.val from hy,ord_pow]
  exact dvd_mul_right _ _

end TameUnits

/- # Independence of prime classes forced by independent residue characters -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] {S: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (hs: PrincipalOutside S) (hw: Wild p ⊆ S)
    {ι: Type} {f: ι → PrimeOf K}

theorem logs_of_tuple (h: Function.Surjective (fun x: S.unit K =>
    fun i => primeLog hz S (f i) x)) :
    Function.Surjective (logs hz S (Set.range f)):=by
  intro y
  obtain ⟨x,hx⟩:=h fun i => y ⟨f i,Set.mem_range_self _⟩
  refine ⟨x,funext fun i => ?_⟩
  obtain ⟨j,hj⟩:=i.property
  rw [show i = ⟨f j,Set.mem_range_self _⟩ from Subtype.ext hj.symm]
  exact congrFun hx j

theorem injective_of_tuple (h: Function.Surjective (fun x: S.unit K =>
    fun i => primeLog hz S (f i) x)): Function.Injective f:=by
  apply (Function.surjective_comp_right_iff_injective (γ:=Target p)).mp
  intro y
  obtain ⟨x,hx⟩:=h y
  exact ⟨fun v => primeLog hz S v x,hx⟩

def PowerIndependent (p: ℕ) [NeZero p] {A: Type} [CommGroup A]
    [Fintype ι] (a: ι → A): Prop:=
  ∀ k: ι → ZMod p,(∏ i,a i ^ (k i).val) = 1 → ∀ i,k i = 0

variable [IsTotallyComplex K] [Finite S] [Fintype ι]

include hs hw in
theorem independence (hout: ∀ i,f i ∉ S) (h: Function.Surjective (fun x: S.unit K =>
    fun i => primeLog hz S (f i) x)) :
    PowerIndependent p (fun i => primeClass S p (f i)):=by
  classical
  intro k hk
  let x:=∏ i,generatorAt S (f i) ^ (k i).val
  have he: classMap S p x = 1:=by
    unfold x
    rw [map_prod]
    simp only [map_pow]
    exact hk
  have hr (v: PrimeOf K) (hv: v ∉ S) (hd: ord v x ≠ 0): v ∈ Set.range f:=by
    by_contra hn
    apply hd
    unfold x
    rw [ord_prod]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ord_pow,(gen_valuation hs (hout i)).2 v hv (fun e => hn ⟨i,e.symm⟩),mul_zero]
  intro i
  have hd:=ord_divisible hz hs hw (logs_of_tuple hz h) he hr _ (hout i)
  unfold x at hd
  rw [ord_prod,Finset.sum_eq_single i] at hd
  · rw [ord_pow,(gen_valuation hs (hout i)).1,mul_one,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,ZMod.natCast_zmod_val] at hd
    exact hd
  · intro j _ hne
    rw [ord_pow,(gen_valuation hs (hout j)).2 _ (hout i)
      (fun e => hne (injective_of_tuple hz h e.symm)),mul_zero]
  · simp

end TameUnits

/- # A relation on finite vector spaces preserving independent families -/

namespace PrimeGeometry
open scoped LinearAlgebra.Projectivization
open Submodule Projectivization

variable {k V W: Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

structure Matching (k V W: Type) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] where
  rel: V → W → Prop
  total: ∀ x ≠ 0,∃ y,rel x y
  scale: ∀ {x y},rel x y → ∀ {a b: k},a ≠ 0 → b ≠ 0 → rel (a • x) (b • y)
  independent: ∀ {ι: Type} [Fintype ι] {x: ι → V} {y: ι → W},
    (∀ i,rel (x i) (y i)) → LinearIndependent k x → LinearIndependent k y

namespace Matching

variable (R: Matching k V W)

theorem nonzero {x: V} {y: W} (h: R.rel x y) (hx: x ≠ 0): y ≠ 0:=by
  have hi: LinearIndependent k (fun _: Unit => x):=linearIndependent_unique_iff.mpr hx
  exact (R.independent (y:=fun _ => y) (fun _ => h) hi).ne_zero ()

theorem pair {x y: V} {z w: W} (hx: R.rel x z) (hy: R.rel y w)
    (hy' : y ≠ 0) (hne: ∀ a: k,a • y ≠ x): ∀ a: k,a • w ≠ z:=by
  have hi: LinearIndependent k ![x,y]:=linearIndependent_fin2.mpr ⟨hy',hne⟩
  have he: ∀ i,R.rel (![x,y] i) (![z,w] i):=by
    intro i; fin_cases i
    · exact hx
    · exact hy
  exact (linearIndependent_fin2.mp (R.independent he hi)).2

theorem projective_image {x y: V} {z w: W} (hx: R.rel x z) (hy: R.rel y w)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (h: ∃ a: k,a • w = z) :
    Projectivization.mk k x hx' = Projectivization.mk k y hy' :=by
  rw [mk_eq_mk_iff']
  by_contra! hn
  obtain ⟨a,ha⟩:=h
  exact R.pair hx hy hy' hn a ha

theorem injection: ∃ F: V → W,Function.Injective F ∧ F 0 = 0 ∧ ∀ x ≠ 0,R.rel x (F x):=by
  classical
  choose y hy using (fun d: ℙ k V => R.total d.rep d.rep_nonzero)
  let D (x: V) (hx: x ≠ 0):=Projectivization.mk k x hx
  have h (x: V) (hx: x ≠ 0): ∃ a: k,a • (D x hx).rep = x:=
    (mk_eq_mk_iff' k _ _ hx (D x hx).rep_nonzero).mp (mk_rep _).symm
  choose a ha using h
  have hn (x: V) (hx: x ≠ 0): a x hx ≠ 0:=by
    intro he
    have hr:=ha x hx
    rw [he,zero_smul] at hr
    exact hx hr.symm
  let F (x: V):=if hx: x ≠ 0 then a x hx • y (D x hx) else 0
  have hF (x: V) (hx: x ≠ 0): R.rel x (F x):=by
    have hh:=R.scale (hy (D x hx)) (hn x hx) (hn x hx)
    rw [ha] at hh
    unfold F; rw [dif_pos hx]; exact hh
  have h0: F 0 = 0:=by simp [F]
  refine ⟨F,?_,h0,hF⟩
  intro x z he
  by_cases hx: x = 0
  · by_contra hne
    exact R.nonzero (hF z (hx ▸ Ne.symm hne)) (hx ▸ Ne.symm hne) (he.symm.trans (hx ▸ h0))
  by_cases hz: z = 0
  · exact False.elim (R.nonzero (hF x hx) hx (he.trans (hz ▸ h0)))
  have hd: D x hx = D z hz:=R.projective_image (hF x hx) (hF z hz) hx hz ⟨1,by rw [one_smul,he]⟩
  unfold F at he
  rw [dif_pos hx,dif_pos hz,hd] at he
  have hc:=smul_left_injective k (R.nonzero (hy (D z hz)) (D z hz).rep_nonzero) he
  have hh:=ha x hx
  rw [hd,hc,ha] at hh
  exact hh.symm

end Matching
end PrimeGeometry

/- # Finite incidence comparison -/

namespace PrimeGeometry
open Submodule Module
variable {k V W: Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Finite V] [Finite W]

namespace Matching

variable (R: Matching k V W)

omit [Finite V] in
theorem bijection (hc: Nat.card W ≤ Nat.card V) :
    ∃ F: V ≃ W,F 0 = 0 ∧ ∀ x ≠ 0,R.rel x (F x):=by
  obtain ⟨f,hi,hz,hr⟩:=R.injection
  have hb:=(Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,le_antisymm (Nat.card_le_card_of_injective _ hi) hc⟩
  exact ⟨Equiv.ofBijective _ hb,hz,hr⟩

variable {F: V ≃ W} (hf: ∀ x ≠ 0,R.rel x (F x))

include hf in
theorem spans {ι: Type} [Fintype ι] {a: ι → V} {b: ι → W}
    (hr: ∀ i,R.rel (a i) (b i)) (ha: LinearIndependent k a) (x: V) :
    x ∈ span k (Set.range a) ↔ F x ∈ span k (Set.range b):=by
  have hb:=R.independent hr ha
  let A:=span k (Set.range a)
  let B:=span k (Set.range b)
  have h (v: V) (hB: F v ∈ B): v ∈ A:=by
    by_contra hn
    have he: ∀ i: Option ι,R.rel (Option.casesOn' i v a) (Option.casesOn' i (F v) b):=by
      rintro (_ | i)
      · exact hf v (fun e => hn (e ▸ A.zero_mem))
      · exact hr i
    exact (linearIndependent_option'.mp (R.independent he (ha.option hn))).2 hB
  let f: B → A:=fun y => ⟨F.symm y.val,h _ (by rw [F.apply_symm_apply]; exact y.property)⟩
  have hinj: Function.Injective f:=fun _ _ e => Subtype.ext (F.symm.injective (congrArg Subtype.val e))
  have hc: Nat.card B = Nat.card A:=by
    rw [Module.natCard_eq_pow_finrank (K:=k),Module.natCard_eq_pow_finrank (K:=k) (V:=A)]
    exact congrArg _ ((finrank_span_eq_card hb).trans (finrank_span_eq_card ha).symm)
  have hsur:=((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,hc⟩).surjective
  refine ⟨fun hx => ?_,h _⟩
  obtain ⟨y,hy⟩:=hsur ⟨x,hx⟩
  have he: F.symm y.val = x:=congrArg Subtype.val hy
  rw [← he,F.apply_symm_apply]
  exact y.property

include hf in
theorem lines {v: V} {w: W} (hr: R.rel v w) (hv: v ≠ 0) (x: V) :
    x ∈ k ∙ v ↔ F x ∈ k ∙ w:=by
  have h:=R.spans hf (a:=fun _: Unit => v) (b:=fun _ => w)
    (fun _ => hr) (linearIndependent_unique_iff.mpr hv) x
  simpa only [Set.range_const] using h

include hf in
theorem planes {v u: V} (hu: u ≠ 0) (hv: ∀ a: k,a • u ≠ v) (x: V) :
    x ∈ span k {v,u} ↔ F x ∈ span k {F v,F u}:=by
  have hvi: LinearIndependent k ![v,u]:=linearIndependent_fin2.mpr ⟨hu,hv⟩
  have hr: ∀ i,R.rel (![v,u] i) (![F v,F u] i):=by
    intro i; fin_cases i
    · exact hf _ (hvi.ne_zero 0)
    · exact hf _ hu
  simpa [Set.pair_comm] using R.spans hf hr hvi x

end Matching
end PrimeGeometry

/- # Corresponding hyperplanes -/

namespace PrimeGeometry
open Submodule Module
variable {k V W: Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Finite V] [Finite W]

omit [Finite V] in
theorem pick_axis (e: V) (he: e ≠ 0): ∃ φ: V →ₗ[k] k,φ e = 1:=by
  obtain ⟨f,hf,_⟩:=Submodule.exists_le_ker_of_notMem (K:=k)
    (show e ∉ (⊥ : Submodule k V) by simpa using he)
  exact ⟨(f e)⁻¹ • f,by simp [hf]⟩

theorem basis_subspace (H: Submodule k V) :
    ∃ a: Fin (finrank k H) → V,LinearIndependent k a ∧ span k (Set.range a) = H:=by
  let b:=Module.finBasis k H
  refine ⟨H.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr H.subtype_injective),?_⟩
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]

theorem ker_rank {φ: V →ₗ[k] k} {e: V} (h: φ e = 1) :
    finrank k φ.ker + 1 = finrank k V:=
  Module.Dual.finrank_ker_add_one_of_ne_zero (show φ ≠ 0 by intro e; simp [e] at h)

theorem equal_dimension [Finite k] (E: V ≃ W): finrank k V = finrank k W:=by
  let: Fintype k:=Fintype.ofFinite _
  have ht: Nat.card k ≠ 1:=by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card.ne'
  apply pow_right_injective₀ (Nat.card_pos (α:=k)) ht
  exact (Module.natCard_eq_pow_finrank (K:=k) (V:=V)).symm.trans
    ((Nat.card_congr E).trans Module.natCard_eq_pow_finrank)

theorem Matching.hyperplane [Finite k] (R: Matching k V W) {F: V ≃ W}
    (hf: ∀ x ≠ 0,R.rel x (F x)) {φ: V →ₗ[k] k} {e: V} (h: φ e = 1) :
    ∃ ψ: W →ₗ[k] k,ψ (F e) = 1 ∧ ∀ v,φ v = 0 ↔ ψ (F v) = 0:=by
  classical
  obtain ⟨a,ha,hs⟩:=basis_subspace φ.ker
  let B:=span k (Set.range (F ∘ a))
  have hr (i): R.rel (a i) ((F ∘ a) i):=hf _ (ha.ne_zero i)
  have hb:=R.independent hr ha
  have hB (v: V): v ∈ φ.ker ↔ F v ∈ B:=hs ▸ R.spans hf hr ha v
  have he: F e ∉ B:=mt (hB e).mpr (by rw [LinearMap.mem_ker,h]; exact one_ne_zero)
  obtain ⟨g,hg,hBg⟩:=Submodule.exists_le_ker_of_notMem he
  let ψ: W →ₗ[k] k:=(g (F e))⁻¹ • g
  have hψ: ψ (F e) = 1:=by simp [ψ,hg]
  have hle: B ≤ ψ.ker:=fun x hx => by
    have hx' :=LinearMap.mem_ker.mp (hBg hx)
    simp [LinearMap.mem_ker,ψ,hx']
  have heq: B = ψ.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hc: finrank k B = finrank k φ.ker:=by rw [finrank_span_eq_card hb,Fintype.card_fin]
    apply Nat.add_right_cancel (m:=1)
    rw [hc,ker_rank h,ker_rank hψ,equal_dimension F]
  exact ⟨ψ,hψ,fun v => by rw [← LinearMap.mem_ker,← LinearMap.mem_ker,← heq,hB]⟩

end PrimeGeometry

/- # Additivity from parallel lines in an affine chart -/

namespace PrimeGeometry
open Module Submodule
variable {k V W: Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem nonparallel_add {f: V → W} (h: ∀ x y,f (x+y) - f y ∈ k ∙ f x)
    (hi: ∀ x y,y ∉ k ∙ x → f y ∉ k ∙ f x)
    {x y: V} (hy: y ∉ k ∙ x): f (x+y) = f x + f y:=by
  obtain ⟨a,ha⟩:=mem_span_singleton.mp (h x y)
  obtain ⟨b,hb⟩:=mem_span_singleton.mp (h y x)
  rw [add_comm y x] at hb
  have he: (b-1) • f y = (a-1) • f x:=by
    rw [sub_smul,sub_smul,hb,ha,one_smul,one_smul]
    abel
  have hb' : b = 1:=by
    by_contra hn
    apply hi x y hy
    refine mem_span_singleton.mpr ⟨(b-1)⁻¹*(a-1),?_⟩
    rw [mul_smul,← he,inv_smul_smul₀ (sub_ne_zero.mpr hn)]
  rw [hb',one_smul] at hb
  exact (sub_eq_iff_eq_add.mp hb.symm).trans (add_comm _ _)

theorem nonparallel_exists [Finite V] (hr: 2 ≤ finrank k V) {x: V} (hx: x ≠ 0) :
    ∃ z,z ∉ k ∙ x:=by
  by_contra! hn
  have he: k ∙ x = ⊤ :=top_unique (fun z _ => hn z)
  have hh:=finrank_span_singleton (K:=k) hx
  rw [he,finrank_top] at hh
  omega

theorem parallel_add [Finite V] (hr: 2 ≤ finrank k V)
    {f: V → W} (hf: f 0 = 0) (h: ∀ x y,f (x+y) - f y ∈ k ∙ f x)
    (hi: ∀ x y,y ∉ k ∙ x → f y ∉ k ∙ f x) (x y: V): f (x+y) = f x + f y:=by
  by_cases hxy: y ∈ k ∙ x
  · by_cases hx: x = 0
    · rw [hx,hf,zero_add,zero_add]
    obtain ⟨z,hz⟩:=nonparallel_exists hr hx
    have hzy: z ∉ k ∙ y:=mt (show z ∈ k ∙ y → z ∈ k ∙ x from
      fun h => ((span_singleton_le_iff_mem _ _).mpr hxy) h) hz
    have hza: z ∉ k ∙ (x+y):=by
      intro hh
      exact hz (((span_singleton_le_iff_mem _ _).mpr ((k ∙ x).add_mem (mem_span_singleton_self x) hxy)) hh)
    have hzx: y+z ∉ k ∙ x:=by
      intro hd
      exact hz (by simpa using (k ∙ x).sub_mem hd hxy)
    apply add_right_cancel (b:=f z)
    rw [← nonparallel_add h hi hza,add_assoc,nonparallel_add h hi hzx,nonparallel_add h hi hzy,add_assoc]
  · exact nonparallel_add h hi hxy

end PrimeGeometry

/- # The projective correspondence in an affine chart -/

namespace PrimeGeometry
open Module Submodule

structure Chart (k V W: Type) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (R: Matching k V W) where
  F: V ≃ W
  related: ∀ x ≠ 0,R.rel x (F x)
  φ: V →ₗ[k] k
  ψ: W →ₗ[k] k
  e: V
  hφ: φ e = 1
  hψ: ψ (F e) = 1
  aligned: ∀ v,φ v = 0 ↔ ψ (F v) = 0

namespace Chart
variable {k V W: Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {R: Matching k V W} (C: Chart k V W R)

abbrev point (x: C.φ.ker):=C.e + x.val
noncomputable def g (x: C.φ.ker):=
  (C.ψ (C.F (C.point x)))⁻¹ • C.F (C.point x) - C.F C.e

theorem φ_point (x: C.φ.ker): C.φ (C.point x) = 1:=by
  rw [point,map_add,C.hφ,LinearMap.mem_ker.mp x.property,add_zero]

theorem ψ_ne (x: C.φ.ker): C.ψ (C.F (C.point x)) ≠ 0:=
  fun h => one_ne_zero ((C.φ_point x).symm.trans ((C.aligned _).mpr h))

theorem g_zero: C.g 0 = 0:=by simp [g,point,C.hψ]

theorem ψ_g (x: C.φ.ker): C.ψ (C.g x) = 0:=by
  rw [g,map_sub,map_smul,smul_eq_mul,inv_mul_cancel₀ (C.ψ_ne x),C.hψ,sub_self]

variable [Finite V] [Finite W]

theorem g_ne {x: C.φ.ker} (hx: x ≠ 0): C.g x ≠ 0:=by
  have he: C.e ≠ 0:=fun h => one_ne_zero (C.hφ.symm.trans (by rw [h,map_zero]))
  intro h
  have h' : C.F (C.point x) ∈ k ∙ C.F C.e:=by
    refine mem_span_singleton.mpr ⟨C.ψ (C.F (C.point x)),?_⟩
    rw [← sub_eq_zero.mp (show (C.ψ (C.F (C.point x)))⁻¹ • C.F (C.point x) - C.F C.e = 0 from h),
      smul_inv_smul₀ (C.ψ_ne x)]
  have hh:=(R.lines C.related (C.related _ he) he _).mpr h'
  obtain ⟨a,ha⟩:=mem_span_singleton.mp hh
  have he' :=congrArg C.φ ha
  rw [C.φ_point,map_smul,C.hφ,smul_eq_mul,mul_one] at he'
  rw [he',one_smul,point] at ha
  exact hx (Subtype.ext (left_eq_add.mp ha))

theorem direction {x: C.φ.ker} (hx: x ≠ 0) (y: C.φ.ker) :
    C.g (x+y) - C.g y ∈ k ∙ C.F x:=by
  have hn: x.val ≠ 0:=fun h => hx (Subtype.ext h)
  have hn' (a: k): a • x.val ≠ C.point y:=by
    intro h
    have hh:=congrArg C.φ h
    rw [C.φ_point,map_smul,LinearMap.mem_ker.mp x.property,smul_zero] at hh
    exact zero_ne_one hh
  have hl: C.point (x+y) ∈ span k {C.point y,x.val}:=by
    refine mem_span_pair.mpr ⟨1,1,?_⟩
    simp only [point,one_smul,Submodule.coe_add]
    abel
  obtain ⟨a,b,ha⟩:=mem_span_pair.mp ((R.planes C.related hn hn' _).mp hl)
  have he:=congrArg C.ψ ha
  rw [map_add,map_smul,map_smul,(C.aligned _).mp (LinearMap.mem_ker.mp x.property),smul_zero,
    add_zero,smul_eq_mul] at he
  have hc: (C.ψ (C.F (C.point (x+y))))⁻¹ * a = (C.ψ (C.F (C.point y)))⁻¹:=by
    apply mul_right_cancel₀ (C.ψ_ne y)
    rw [mul_assoc,he,inv_mul_cancel₀ (C.ψ_ne _),inv_mul_cancel₀ (C.ψ_ne _)]
  refine mem_span_singleton.mpr ⟨(C.ψ (C.F (C.point (x+y))))⁻¹ * b,?_⟩
  unfold g
  rw [sub_sub_sub_cancel_right]
  generalize C.ψ (C.F (C.point (x+y))) = t at hc ⊢
  rw [← ha,smul_add,← mul_smul,← mul_smul,hc,add_sub_cancel_left]

end Chart
end PrimeGeometry

/- # Additivity of the chart and normalization on all vectors -/

namespace PrimeGeometry
open Module Submodule
namespace Chart
variable {k V W: Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Finite V] [Finite W] {R: Matching k V W} (C: Chart k V W R)

theorem g_line (x: C.φ.ker) (hx: x ≠ 0): k ∙ C.g x = k ∙ C.F x:=by
  have h:=C.direction hx 0
  rw [add_zero,C.g_zero,sub_zero] at h
  obtain ⟨a,ha⟩:=mem_span_singleton.mp h
  have hn: a ≠ 0:=fun he => C.g_ne hx (by rw [← ha,he,zero_smul])
  rw [← ha,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn)]

theorem differences (x y: C.φ.ker): C.g (x+y) - C.g y ∈ k ∙ C.g x:=by
  by_cases hx: x = 0
  · rw [hx,zero_add,sub_self]; exact zero_mem _
  rw [C.g_line _ hx]
  exact C.direction hx y

theorem not_parallel (x y: C.φ.ker) (h: y ∉ k ∙ x): C.g y ∉ k ∙ C.g x:=by
  have hy: y ≠ 0:=fun e => h (e ▸ zero_mem _)
  by_cases hx: x = 0
  · rw [hx,C.g_zero,span_zero_singleton,mem_bot]; exact C.g_ne hy
  intro hh
  rw [C.g_line _ hx] at hh
  have ht:=(span_singleton_le_iff_mem _ _).mpr hh
  rw [C.g_line _ hy] at ht
  have h1: x.val ≠ 0:=fun e => hx (Subtype.ext e)
  have he:=(R.lines C.related (C.related _ h1) h1 y.val).mpr
    (ht (mem_span_singleton_self _))
  obtain ⟨a,ha⟩:=mem_span_singleton.mp he
  exact h (mem_span_singleton.mpr ⟨a,Subtype.ext ha⟩)

theorem g_add (hr: 3 ≤ finrank k V) (x y: C.φ.ker): C.g (x+y) = C.g x + C.g y:=
  parallel_add (by have:=ker_rank C.hφ; omega) C.g_zero C.differences C.not_parallel x y

omit [Finite V] [Finite W] in
noncomputable def remainder: V →ₗ[k] C.φ.ker:=
  (LinearMap.id (R:=k) (M:=V) - C.φ.smulRight C.e).codRestrict C.φ.ker (by
    intro v
    rw [LinearMap.mem_ker]
    change C.φ (v-C.φ v • C.e) = 0
    rw [map_sub,map_smul,C.hφ,smul_eq_mul,mul_one,sub_self])

omit [Finite V] [Finite W] in
theorem remainder_val (v: V): (C.remainder v).val = v-C.φ v • C.e:=rfl

omit [Finite V] [Finite W] in
theorem remainder_point (x: C.φ.ker): C.remainder (C.point x) = x:=by
  apply Subtype.ext
  rw [remainder_val,C.φ_point,one_smul,point,add_sub_cancel_left]

end Chart
end PrimeGeometry

/- # Projective linearity over a prime field -/

namespace PrimeGeometry
open Module Submodule
variable {p: ℕ} [Fact p.Prime] {V W: Type}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Finite V] [Finite W]

namespace Chart
variable {R: Matching (ZMod p) V W} (C: Chart (ZMod p) V W R)
    (hr: 3 ≤ finrank (ZMod p) V)

noncomputable def extend: V →ₗ[ZMod p] W:=
  C.φ.smulRight (C.F C.e) +
    ((AddMonoidHom.toZModLinearMap p (show C.φ.ker →+ W from
      ⟨⟨C.g,C.g_zero⟩,C.g_add hr⟩)).comp C.remainder)

theorem extend_eq (v: V): C.extend hr v = C.φ v • C.F C.e + C.g (C.remainder v):=rfl

theorem extend_inj: Function.Injective (C.extend hr):=by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  rw [LinearMap.mem_ker,C.extend_eq] at hv
  have he:=congrArg C.ψ hv
  rw [map_add,map_smul,C.hψ,C.ψ_g,smul_eq_mul,mul_one,add_zero,map_zero] at he
  rw [he,zero_smul,zero_add] at hv
  have ht:=not_ne_iff.mp (mt C.g_ne (not_ne_iff.mpr hv))
  have hd: (C.remainder v).val = 0:=congrArg Subtype.val ht
  rw [C.remainder_val,he,zero_smul,sub_zero] at hd
  exact hd

theorem extend_point (x: C.φ.ker) :
    C.extend hr (C.point x) = (C.ψ (C.F (C.point x)))⁻¹ • C.F (C.point x):=by
  rw [C.extend_eq,C.φ_point,one_smul,C.remainder_point,g,add_sub_cancel]

theorem extend_line {v: V} (hv: v ≠ 0): C.extend hr v ∈ ZMod p ∙ C.F v:=by
  by_cases h: C.φ v = 0
  · have hm: (C.remainder v).val = v:=by rw [C.remainder_val,h,zero_smul,sub_zero]
    have hn: C.remainder v ≠ 0:=fun e => hv (hm.symm.trans (congrArg Subtype.val e))
    rw [C.extend_eq,h,zero_smul,zero_add]
    have hh:=mem_span_singleton_self (R:=ZMod p) (C.g (C.remainder v))
    rw [C.g_line _ hn,hm] at hh
    exact hh
  · let w:=(C.φ v)⁻¹ • v
    have hw: C.φ w = 1:=by unfold w; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]
    have he: C.point (C.remainder w) = w:=by
      rw [point,C.remainder_val,hw,one_smul,add_sub_cancel]
    have he' :=C.extend_point hr (C.remainder w)
    rw [he] at he'
    have hm:=(R.lines C.related (C.related _ hv) hv w).mp (mem_span_singleton.mpr ⟨_,rfl⟩)
    have hmw: C.extend hr w ∈ ZMod p ∙ C.F v:=he' ▸ (ZMod p ∙ C.F v).smul_mem _ hm
    have hmw' :=(ZMod p ∙ C.F v).smul_mem (C.φ v) hmw
    unfold w at hmw'
    rw [map_smul,smul_inv_smul₀ h] at hmw'
    exact hmw'

end Chart

theorem Matching.linearize (R: Matching (ZMod p) V W)
    (hr: 3 ≤ finrank (ZMod p) V) (hc: Nat.card W ≤ Nat.card V) :
    ∃ T: V ≃ₗ[ZMod p] W,∀ x y,x ≠ 0 → R.rel x y → ∃ c: ZMod p,c ≠ 0 ∧ T x = c • y:=by
  have: Nontrivial V:=(finrank_pos_iff (R:=ZMod p)).mp (by omega)
  obtain ⟨e,he⟩:=exists_ne (0: V)
  obtain ⟨φ,hφ⟩:=pick_axis (k:=ZMod p) e he
  obtain ⟨F,_,hf⟩:=R.bijection hc
  obtain ⟨ψ,hψ,h⟩:=R.hyperplane hf hφ
  let C: Chart (ZMod p) V W R:=⟨F,hf,φ,ψ,e,hφ,hψ,h⟩
  let T:=LinearEquiv.ofBijective (C.extend hr)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨C.extend_inj hr,Nat.card_congr F⟩)
  refine ⟨T,fun x y hx hxy => ?_⟩
  have h1:=(R.lines hf hxy hx x).mp (mem_span_singleton_self x)
  have h2: T x ∈ ZMod p ∙ y:=((span_singleton_le_iff_mem _ _).mpr h1) (C.extend_line hr hx)
  obtain ⟨c,hc⟩:=mem_span_singleton.mp h2
  exact ⟨c,fun he => hx (T.injective (by rw [← hc,he,zero_smul,map_zero])),hc.symm⟩

end PrimeGeometry

/- # Applying projective linearity to a family of characters -/

namespace PrimeGeometry
open Submodule Module

variable {k V W: Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem eval_surj {ι: Type} [Finite V] {b: ι → Dual k V} (h: LinearIndependent k b) :
    Function.Surjective (fun x: V => fun i => b i x):=by
  intro y
  let e:=Module.Basis.span h
  obtain ⟨f,hf⟩:=((e.constr k) y).exists_extend
  obtain ⟨x,hx⟩:=(Module.evalEquiv k V).surjective f
  refine ⟨x,funext fun i => ?_⟩
  have he:=DFunLike.congr_fun hf (e i)
  rw [← hx,e.constr_basis] at he
  unfold e at he
  rw [Module.Basis.span_apply] at he
  exact he

theorem rescale {ι: Type} {x y: ι → V} (h: LinearIndependent k x)
    (he: ∀ i,∃ a: k,a ≠ 0 ∧ y i = a • x i): LinearIndependent k y:=by
  choose a ha hy using he
  let u (i):=Units.mk0 (a i) (ha i)
  exact (show u • x = y from funext fun i => (hy i).symm) ▸ h.units_smul u

theorem compare_directions {p: ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    [Finite V] [Finite W] {I: Type} (a: I → W) (b: I → V)
    (hr: 3 ≤ finrank (ZMod p) V) (hc: Nat.card W ≤ Nat.card V)
    (hd: ∀ x ≠ 0,∃ i,∃ s: ZMod p,s ≠ 0 ∧ b i = s • x)
    (hi: ∀ {ι: Type} [Fintype ι] (j: ι → I),LinearIndependent (ZMod p) (b ∘ j) →
      LinearIndependent (ZMod p) (a ∘ j)) :
    ∃ T: W ≃ₗ[ZMod p] V,∀ i,b i ≠ 0 → ∃ c: ZMod p,c ≠ 0 ∧ T (a i) = c • b i:=by
  let r (x: V) (y: W):=∃ i,(∃ s: ZMod p,s ≠ 0 ∧ b i = s • x) ∧
    ∃ t: ZMod p,t ≠ 0 ∧ y = t • a i
  have ht: ∀ x ≠ 0,∃ y,r x y:=by
    intro x hx
    obtain ⟨i,h⟩:=hd x hx
    exact ⟨a i,i,h,1,one_ne_zero,(one_smul _ _).symm⟩
  have hs: ∀ {x y},r x y → ∀ {s t: ZMod p},s ≠ 0 → t ≠ 0 → r (s • x) (t • y):=by
    rintro x y ⟨i,⟨u,hu,he⟩,v,hv,hf⟩ s t hs ht
    refine ⟨i,⟨u * s⁻¹,mul_ne_zero hu (inv_ne_zero hs),?_⟩,t*v,mul_ne_zero ht hv,?_⟩
    · rw [mul_smul,inv_smul_smul₀ hs,he]
    · rw [hf,mul_smul]
  have hl {ι: Type} [Fintype ι] {x: ι → V} {y: ι → W}
      (h: ∀ i,r (x i) (y i)) (hx: LinearIndependent (ZMod p) x): LinearIndependent (ZMod p) y:=by
    choose j hb ha using h
    exact rescale (hi j (rescale hx hb)) ha
  let R: Matching (ZMod p) V W:=⟨r,ht,hs,hl⟩
  obtain ⟨T,hT⟩:=R.linearize hr hc
  refine ⟨T.symm,fun i h => ?_⟩
  have h' : R.rel (b i) (a i):=⟨i,⟨1,one_ne_zero,(one_smul _ _).symm⟩,1,one_ne_zero,(one_smul _ _).symm⟩
  obtain ⟨c,hc,he⟩:=hT (b i) (a i) h h'
  refine ⟨c⁻¹,inv_ne_zero hc,T.injective ?_⟩
  rw [T.apply_symm_apply,map_smul,he,inv_smul_smul₀ hc]

end PrimeGeometry

/- # Duality of power classes in exponent p -/

namespace TameUnits
open Module RamificationRank
variable (p: ℕ) (G: Type) [CommGroup G]

abbrev Classes:=Additive (G ⧸ (power G p).range)

theorem mod_power (x: G ⧸ (power G p).range): x^p = 1:=by
  obtain ⟨a,rfl⟩:=QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact ⟨a,rfl⟩

noncomputable instance classes_module: Module (ZMod p) (Classes p G):=
  AddCommGroup.zmodModule (mod_power p G)

abbrev CharacterSpace:=Dual (ZMod p) (Classes p G)

variable {G}
def cls (x: G): Classes p G:=Additive.ofMul (x: G ⧸ (power G p).range)

theorem cls_surj: Function.Surjective (cls p (G:=G)):=
  Additive.ofMul.surjective.comp QuotientGroup.mk_surjective

theorem cls_pow (x: G) (n: ℕ): cls p (x^n) = n • cls p x:=by
  rw [cls,QuotientGroup.mk_pow,ofMul_pow]; rfl

theorem cls_mul (x y: G): cls p (x*y) = cls p x + cls p y:=rfl

theorem cls_eq_zero (x: G): cls p x = 0 ↔ x ∈ (power G p).range:=QuotientGroup.eq_one_iff x

variable {p} [NeZero p]

omit [NeZero p] in
theorem target_pow (x: Target p): x ^ p = 1:=by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

noncomputable def asDual (χ: G →* Target p): CharacterSpace p G:=
  (show Classes p G →+ ZMod p from MonoidHom.toAdditive
    (QuotientGroup.lift (power G p).range χ (by
      rintro _ ⟨x,rfl⟩
      change χ (x^p) = 1
      rw [map_pow,target_pow]))).toZModLinearMap p

omit [NeZero p] in
theorem asDual_apply (χ: G →* Target p) (x: G): asDual χ (cls p x) = (χ x).toAdd:=rfl

noncomputable def asChar (f: CharacterSpace p G): G →* Target p where
  toFun x:=Multiplicative.ofAdd (f (cls p x))
  map_one' :=congrArg Multiplicative.ofAdd (map_zero f)
  map_mul' x y:=congrArg Multiplicative.ofAdd (map_add f (cls p x) (cls p y))

omit [NeZero p] in
theorem asDual_asChar (f: CharacterSpace p G): asDual (asChar f) = f:=by
  ext x
  obtain ⟨x,rfl⟩:=cls_surj p x
  rfl

theorem independent_add {A ι: Type} [CommGroup A] [Fintype ι]
    [Module (ZMod p) (Additive A)] {a: ι → A} (h: PowerIndependent p a) :
    LinearIndependent (ZMod p) (fun i => Additive.ofMul (a i)):=by
  rw [Fintype.linearIndependent_iff]
  intro k hk
  apply h k
  apply Additive.ofMul.injective
  rw [ofMul_prod]
  simpa only [ofMul_pow,← Nat.cast_smul_eq_nsmul (R:=ZMod p),
    ZMod.natCast_zmod_val,ofMul_one] using hk

end TameUnits

/- # Recovering a linear pairing from the detected directions -/

namespace TameUnits
open Module RamificationRank NumberField IsDedekindDomain
variable {p: ℕ} [hp: Fact p.Prime] {G: Type} [CommGroup G]

theorem is_multiple {A: Type} [AddCommGroup A] [Module (ZMod p) A]
    {x y: Dual (ZMod p) A} (hx: x ≠ 0) (h: ∀ a,y a = 0 → x a = 0) :
    ∃ c: ZMod p,c ≠ 0 ∧ y = c • x:=by
  obtain ⟨b,hb⟩: ∃ b,x b ≠ 0:=by
    by_contra! h
    exact hx (LinearMap.ext h)
  have hy:=mt (h b) hb
  refine ⟨y b / x b,div_ne_zero hy hb,LinearMap.ext fun a => ?_⟩
  have he:=h (y b • a - y a • b) (by simp [mul_comm])
  rw [map_sub,map_smul,map_smul,sub_eq_zero,smul_eq_mul,smul_eq_mul] at he
  rw [LinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div,he,mul_div_cancel_right₀ _ hb]

theorem dual_surj [Finite (Classes p G)] {ι: Type} (b: ι → G →* Target p)
    (h: LinearIndependent (ZMod p) (fun i => asDual (b i))) :
    Function.Surjective (fun x => fun i => b i x):=by
  intro c
  obtain ⟨v,hv⟩:=PrimeGeometry.eval_surj h (fun i => (c i).toAdd)
  obtain ⟨x,rfl⟩:=cls_surj p v
  exact ⟨x,funext fun i => Multiplicative.toAdd.injective (congrFun hv i)⟩

variable {K: Type} [Field K] [NumberField K] {S: Set (PrimeOf K)} {ζ: K}
    (hz: IsPrimitiveRoot ζ p)

abbrev DualUnits (p: ℕ) [Fact p.Prime] (S: Set (PrimeOf K)):=CharacterSpace p (↥(S.unit K))

theorem finite_units [Finite S]: Finite (Classes p (↥(S.unit K))):=by
  let:=fg S
  let: Finite (S.unit K ⧸ (power (S.unit K) p).range):=CommGroup.finite_modPow p
  infer_instance

noncomputable instance deficit_module: Module (ZMod p) (Additive (Deficit S p)):=
  AddCommGroup.zmodModule (deficit_pow S p)

noncomputable def direction (S: Set (PrimeOf K)) (v: PrimeOf K): DualUnits p S:=
  asDual (primeLog hz S v)

def Detects (S: Set (PrimeOf K)): Prop:=
  ∀ x: DualUnits p S,x ≠ 0 → ∃ v ∉ S,∀ a: S.unit K,
    primeLog hz S v a = 1 → x (cls p a) = 0

theorem detect_direction (h: Detects hz S) (x: DualUnits p S) (hx: x ≠ 0) :
    ∃ i: {v: PrimeOf K // v ∉ S},∃ s: ZMod p,s ≠ 0 ∧ direction hz S i.val = s • x:=by
  obtain ⟨v,hv,he⟩:=h x hx
  refine ⟨⟨v,hv⟩,is_multiple hx ?_⟩
  intro a ha
  obtain ⟨b,rfl⟩:=cls_surj p a
  exact he b ha

theorem chr_card [Finite S] :
    Nat.card (DualUnits p S) = Nat.card (S.unit K ⧸ (power (S.unit K) p).range):=by
  let: Finite (Classes p (↥(S.unit K))):=finite_units
  rw [Module.natCard_eq_pow_finrank (K:=ZMod p),Subspace.dual_finrank_eq,
    ← Module.natCard_eq_pow_finrank]
  exact Nat.card_congr Additive.toMul

end TameUnits

/- # From Kummer detection to a power pairing -/

namespace TameUnits
open Module RamificationRank NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] {S: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)

abbrev Pairing (p: ℕ) [Fact p.Prime] (S: Set (PrimeOf K)):=
  Additive (Deficit S p) ≃ₗ[ZMod p] DualUnits p S

def IsPairing (S: Set (PrimeOf K)) (T: Pairing p S): Prop:=
  ∀ v ∉ S,direction hz S v ≠ 0 → ∃ c: ZMod p,c ≠ 0 ∧
    T (Additive.ofMul (primeClass S p v)) = c • direction hz S v

variable [Finite S]

include hz in
theorem chr_dimension: finrank (ZMod p) (DualUnits p S) = rank (S.unit K) + 1:=by
  let: Finite (Classes p (↥(S.unit K))):=finite_units
  have hc:=(chr_card (p:=p) (S:=S)).trans (power_size S hz)
  rw [Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_zmod] at hc
  exact pow_right_injective₀ hp.out.pos hp.out.ne_one hc

variable [IsTotallyComplex K]

theorem pairing_of_detection (hs: PrincipalOutside S) (hw: Wild p ⊆ S)
    (hr: 3 ≤ rank (S.unit K) + 1) (hd: Detects hz S) :
    ∃ T: Pairing p S,IsPairing hz S T:=by
  let: Finite (Classes p (↥(S.unit K))):=finite_units
  let: Finite (Deficit S p):=deficit_finite _ _
  let: Finite (DualUnits p S):=Module.finite_of_finite (ZMod p) (M:=DualUnits p S)
  let I:={v: PrimeOf K // v ∉ S}
  let a: I → Additive (Deficit S p):=fun v => Additive.ofMul (primeClass S p v.val)
  let b: I → DualUnits p S:=fun v => direction hz S v.val
  have hi {ι: Type} [Fintype ι] (j: ι → I) (h: LinearIndependent (ZMod p) (b ∘ j)) :
      LinearIndependent (ZMod p) (a ∘ j):=by
    have hsur:=dual_surj (fun i => primeLog hz S (j i).val) h
    exact independent_add (independence hz hs hw (f:=fun i => (j i).val)
      (fun i => (j i).property) hsur)
  have hc: Nat.card (Additive (Deficit S p)) ≤ Nat.card (DualUnits p S):=by
    rw [Nat.card_congr Additive.toMul,chr_card]
    exact local_rank hz hs hw
  obtain ⟨T,hT⟩:=PrimeGeometry.compare_directions a b
    (hr.trans_eq (chr_dimension (S:=S) hz).symm) hc (detect_direction hz hd) hi
  exact ⟨T,fun v hv => hT ⟨v,hv⟩⟩

end TameUnits

/- # Finite Galois overfields containing specified elements -/

namespace TameRadicals

open NumberField IntermediateField Polynomial

lemma normal_hull (F E: Type) [Field F] [Field E] [CharZero F] [Algebra F E]
    [FiniteDimensional F E] :
    ∃ (L: Type) (_: Field L) (_: Algebra F L) (_: FiniteDimensional F L)
      (_: IsGalois F L),Nonempty (E →ₐ[F] L):=by
  let L:=normalClosure F E (AlgebraicClosure F)
  let f: E →ₐ[F] AlgebraicClosure F:=IsAlgClosed.lift
  let i: E →ₐ[F] L:=f.codRestrict L.toSubalgebra (fun x =>
    f.fieldRange_le_normalClosure (show f x ∈ f.fieldRange from ⟨x,rfl⟩))
  exact ⟨L,inferInstance,L.algebra',normalClosure.is_finiteDimensional _ _ _,
    IsGalois.normalClosure _ _ _,⟨i⟩⟩

/-- Embed an auxiliary finite extension into a finite Galois extension of ℚ. -/
lemma enclose (K E: Type) [Field K] [Field E] [NumberField K] [Algebra K E]
    [FiniteDimensional K E] :
    ∃ (L: Type) (_: Field L) (_: NumberField L) (_: Algebra K L)
      (_: IsScalarTower ℚ K L) (_: IsGalois ℚ L),Nonempty (E →ₐ[K] L):=by
  let: NumberField E:=NumberField.of_module_finite K E
  obtain ⟨L,_,al,_,hg,⟨i⟩⟩:=normal_hull ℚ E
  let: NumberField L:=NumberField.of_module_finite ℚ L
  let: Algebra E L:=i.toRingHom.toAlgebra
  let: Algebra K L:=Algebra.compHom L (algebraMap K E)
  let: IsScalarTower K E L:=IsScalarTower.of_compHom _ _ _
  refine ⟨L,inferInstance,inferInstance,inferInstance,?_,?_,
    ⟨IsScalarTower.toAlgHom K E L⟩⟩
  · refine @IsScalarTower.of_algebraMap_eq' ℚ K L _ _ _ DivisionRing.toRatAlgebra _ DivisionRing.toRatAlgebra ?_
    exact Subsingleton.elim _ _
  · have he: al = DivisionRing.toRatAlgebra:=Subsingleton.elim _ _
    rw [he] at hg
    exact hg

lemma root_exponent {L: Type} [Field L] {m: ℕ} [NeZero m] {u: L}
    (hu: IsPrimitiveRoot u m) {x y: L} (hy: y ≠ 0) (he: x ^ m = y ^ m) :
    ∃ a: ZMod m,x = y * u ^ a.val:=by
  have h: (x / y) ^ m = 1:=by rw [div_pow,he,div_self (pow_ne_zero _ hy)]
  obtain ⟨k,hk,heq⟩:=hu.eq_pow_of_pow_eq_one h
  exact ⟨k,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hk,heq,mul_div_cancel₀ _ hy]⟩

lemma rotation_unique {L: Type} [Field L] {m: ℕ} [NeZero m] {u y: L}
    (hu: IsPrimitiveRoot u m) (hy: y ≠ 0) {i j: ZMod m}
    (h: y * u ^ i.val = y * u ^ j.val): i = j:=by
  exact ZMod.val_injective m (hu.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    (mul_left_cancel₀ hy h))

lemma rotation_add {L: Type} [Field L] {m: ℕ} [NeZero m] {u: L}
    (hu: IsPrimitiveRoot u m) (i j: ZMod m) :
    u ^ (i + j).val = u ^ i.val * u ^ j.val:=by
  rw [ZMod.val_add,← pow_add]
  have h (n: ℕ): u ^ (n % m) = u ^ n:=hu.eq_orderOf ▸ pow_mod_orderOf u n
  exact h _

end TameRadicals

/- # Kummer characters of a finite Galois group -/

namespace TameRadicals
open TameUnits
variable {K L G: Type} [Field K] [Field L] [Algebra K L] [CommGroup G]
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (u: G →* Kˣ)

def Contains (p: ℕ) (L: Type) [Field L] [Algebra K L]: Prop:=
  ∀ a: G,∃ x: L,x^p = algebraMap K L (u a: K)

def Rotates (ζ: K) (σ: Gal(L/K)) (f: CharacterSpace p G): Prop:=
  ∀ a: G,∀ x: L,x^p = algebraMap K L (u a: K) →
    σ x = x * (algebraMap K L ζ)^(f (cls p a)).val

omit hp in
theorem root_nonzero [NeZero p] {a: G} {x: L} (h: x^p = algebraMap K L (u a: K)) :
    x ≠ 0:=by
  intro h0
  apply (u a).ne_zero
  apply (algebraMap K L).injective
  rw [← h,h0,zero_pow (NeZero.ne p),map_zero]

include hz in
theorem exists_rotation (hr: Contains u p L) (σ: Gal(L/K)) :
    ∃ f: CharacterSpace p G,Rotates u ζ σ f:=by
  let z:=algebraMap K L ζ
  have hz' : IsPrimitiveRoot z p:=hz.map_of_injective (algebraMap K L).injective
  have hc (a: G): ∃ i: ZMod p,∀ x: L,x^p = algebraMap K L (u a: K) →
      σ x = x * z^i.val:=by
    obtain ⟨y,hy⟩:=hr a
    have hn:=root_nonzero u hy
    obtain ⟨i,hi⟩:=root_exponent hz' hn (show (σ y)^p = y^p by rw [← map_pow,hy,σ.commutes])
    refine ⟨i,fun x hx => ?_⟩
    obtain ⟨j,rfl⟩:=root_exponent hz' hn (hx.trans hy.symm)
    rw [map_mul,map_pow,hi,show σ z = z from σ.commutes ζ,mul_right_comm]
  choose c h using hc
  have hone: c 1 = 0:=by
    have he:=h 1 1 (by simp)
    apply rotation_unique hz' (one_ne_zero: (1:L) ≠ 0)
    rw [← he,map_one,ZMod.val_zero,pow_zero,mul_one]
  have hmul (a b: G): c (a*b) = c a + c b:=by
    obtain ⟨x,hx⟩:=hr a
    obtain ⟨y,hy⟩:=hr b
    have he:=h (a*b) (x*y) (by rw [mul_pow,hx,hy,map_mul,Units.val_mul,map_mul])
    apply rotation_unique hz' (mul_ne_zero (root_nonzero u hx) (root_nonzero u hy))
    rw [← he,map_mul,h a _ hx,h b _ hy,rotation_add hz',mul_mul_mul_comm]
  let χ: G →* Target p:=⟨⟨fun a => Multiplicative.ofAdd (c a),congrArg Multiplicative.ofAdd hone⟩,
    fun a b => congrArg Multiplicative.ofAdd (hmul a b)⟩
  exact ⟨asDual χ,h⟩

include hz in
theorem rotate_mul {σ τ: Gal(L/K)} {f g: CharacterSpace p G}
    (h: Rotates u ζ σ f) (h' : Rotates u ζ τ g): Rotates u ζ (σ*τ) (f+g):=by
  intro a x hx
  change σ (τ x) = _
  rw [h' a x hx,map_mul,h a x hx,map_pow,σ.commutes,LinearMap.add_apply,
    rotation_add (hz.map_of_injective (algebraMap K L).injective),mul_assoc]

end TameRadicals

/- # A simultaneous Kummer prescription with relations -/

namespace TameRadicals
open TameUnits Module
variable {K L G: Type} [Field K] [Field L] [Algebra K L] [CommGroup G]
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    (u: G →* Kˣ)

include hz in
theorem rot_space (L: Type) [Field L] [Algebra K L] :
    ∃ W: Submodule (ZMod p) (CharacterSpace p G),
      ∀ f,f ∈ W ↔ ∃ σ: Gal(L/K),Rotates u ζ σ f:=by
  let S: AddSubmonoid (CharacterSpace p G):={
    carrier:={f | ∃ σ: Gal(L/K),Rotates u ζ σ f}
    zero_mem' :=⟨1,by intro a x _; simp⟩
    add_mem' :=by
      rintro f g ⟨σ,hσ⟩ ⟨τ,hτ⟩
      exact ⟨σ*τ,rotate_mul hz u hσ hτ⟩ }
  let W: Submodule (ZMod p) (CharacterSpace p G):=
    { S with
      smul_mem' :=fun c f hf => by
        change c • f ∈ S
        have h:=S.nsmul_mem hf c.val
        simpa only [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] using h }
  exact ⟨W,fun _ => Iff.rfl⟩

include hz in
theorem prescribe [Finite (Classes p G)] [FiniteDimensional K L] [IsGalois K L]
    (hr: Contains u p L) (f: CharacterSpace p G)
    (hc: ∀ (a: G) (y: K),y^p = (u a: K) → f (cls p a) = 0) :
    ∃ σ: Gal(L/K),Rotates u ζ σ f:=by
  obtain ⟨W,hW⟩:=rot_space hz u L
  rw [← hW]
  by_contra hn
  obtain ⟨φ,hφ,hk⟩:=Submodule.exists_le_ker_of_notMem hn
  obtain ⟨a,rfl⟩:=(Module.evalEquiv (ZMod p) (Classes p G)).surjective φ
  obtain ⟨b,rfl⟩:=cls_surj p a
  obtain ⟨x,hx⟩:=hr b
  have hx' : x ∈ Set.range (algebraMap K L):=by
    apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro σ
    obtain ⟨g,hg⟩:=exists_rotation hz u hr σ
    have he: g (cls p b) = 0:=hk ((hW _).mpr ⟨σ,hg⟩)
    rw [hg b x hx,he,ZMod.val_zero,pow_zero,mul_one]
  obtain ⟨y,rfl⟩:=hx'
  exact hφ (hc b y ((algebraMap K L).injective (by rw [map_pow,hx])))

include hz in
theorem rotate_zero {σ: Gal(L/K)} {f: CharacterSpace p G}
    (h: Rotates u ζ σ f) {a: G} {x: L} (hx: x^p = algebraMap K L (u a: K)) :
    σ x = x ↔ f (cls p a) = 0:=by
  rw [h a x hx]
  constructor
  · intro he
    apply rotation_unique (hz.map_of_injective (algebraMap K L).injective) (root_nonzero u hx)
    rw [he,ZMod.val_zero,pow_zero,mul_one]
  · intro he
    rw [he,ZMod.val_zero,pow_zero,mul_one]

end TameRadicals

/- # A single finite normal overfield containing all the prescribed roots -/

namespace TameRadicals
open NumberField IntermediateField TameUnits RamificationRank
variable {K G: Type} [Field K] [NumberField K] [CommGroup G]
    {p: ℕ} [hp: Fact p.Prime] [Finite (Classes p G)]
    (u: G →* Kˣ)

theorem enclose_all :
    ∃ (L: Type) (_: Field L) (_: NumberField L) (_: Algebra K L)
      (_: IsScalarTower ℚ K L) (_: IsGalois ℚ L),Contains u p L:=by
  classical
  let A:=AlgebraicClosure K
  choose r hr using (cls_surj p (G:=G))
  choose b hb using (fun c: Classes p G =>
    IsAlgClosed.exists_pow_nat_eq (algebraMap K A (u (r c): K)) hp.out.pos)
  let E:=IntermediateField.adjoin K (Set.range b)
  let: FiniteDimensional K E:=IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨L,_,_,_,_,_,⟨j⟩⟩:=enclose K E
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  intro a
  let c:=cls p a
  let t: E:=⟨b c,IntermediateField.subset_adjoin K _ (Set.mem_range_self _)⟩
  have ht: t^p = algebraMap K E (u (r c): K):=Subtype.ext (hb c)
  have ha: a / r c ∈ (power G p).range:=by
    rw [← cls_eq_zero,cls,QuotientGroup.mk_div,ofMul_div]
    exact sub_eq_zero.mpr (hr c).symm
  obtain ⟨x,hx⟩:=ha
  have he: x^p * r c = a:=by rw [show x^p = a/r c from hx,div_mul_cancel]
  refine ⟨algebraMap K L (u x: K) * j t,?_⟩
  rw [mul_pow,← map_pow j,ht,j.commutes,← map_pow,← map_mul,← he,map_mul u,map_pow u,
    Units.val_mul,Units.val_pow_eq_pow_val]

end TameRadicals

/- # Finding primes with prescribed stabilizer in a relative Galois group -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8454bdd54eb083edd07c94bd8ae70cd02144513f/proofs/OeisA217785.conjecture_4.R1.H1.R1.H2.lean#L1050-L1068 (via LTS Wiki)
-- Adapted to relative extensions. We keep the absolute degree of the chosen prime.
theorem cyclic_prime (K L: Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)] (bad: Finset ℕ) :
    ∃ w: PrimeOf L,(below K w).asIdeal.absNorm.Prime ∧
      (below K w).asIdeal.absNorm ∉ bad ∧ ∀ σ: Gal(L/K),σ • w.asIdeal = w.asIdeal:=by
  classical
  obtain ⟨A,δ,hδ,ha,hfull⟩:=SunCyclic.full_order_density K L
  have hn:=SunPrimeDensity.not_summable_of_pos_density K A hδ ha
  let good (P: Ideal (𝓞 K)):=∃ (Q: Ideal (𝓞 L)) (t: L ≃ₐ[K] L),Q.IsMaximal ∧
    Q.LiesOver P ∧ IsArithFrobAt (𝓞 K) t Q ∧ orderOf t = Module.finrank K L
  have big (C: ℝ): ∃ S: Finset (Ideal (𝓞 K)),C < ∑ P ∈ S,(P.absNorm: ℝ)⁻¹ ∧
      ∀ P ∈ S,P.IsMaximal ∧ good P:=by
    have hlarge: ∃ T: Finset A,C < ∑ P ∈ T,(P.val.asIdeal.absNorm: ℝ)⁻¹:=by
      by_contra! h
      exact hn (summable_of_sum_le (by intro P; positivity) h)
    obtain ⟨T,hT⟩:=hlarge
    let j (P: A):=P.val.asIdeal
    have hj: Function.Injective j:=IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
    refine ⟨T.image j,?_,?_⟩
    · rwa [Finset.sum_image hj.injOn]
    · intro P hP
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hP
      exact ⟨inferInstanceAs x.val.asIdeal.IsMaximal,hfull x.val x.prop⟩
  obtain ⟨P,hp,hout,Q,t,hQ,hQP,ht,hord⟩:=SunGenerators.pick_prime good big bad
  let: Q.IsMaximal:=hQ
  let: Q.LiesOver P:=hQP
  let w: PrimeOf L:=⟨Q,inferInstance,Ideal.IsMaximal.ne_bot_of_isIntegral_int Q⟩
  have he: (below K w).asIdeal = P:=(Q.over_def P).symm
  have htop: Subgroup.zpowers t = ⊤ :=Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers,hord,IsGalois.card_aut_eq_finrank])
  have hle:=Subgroup.zpowers_le.mpr ht.mem_stabilizer
  rw [htop] at hle
  refine ⟨w,he ▸ hp,he ▸ hout,fun σ => ?_⟩
  exact show σ ∈ MulAction.stabilizer Gal(L/K) Q from hle (Subgroup.mem_top _)

end TameUnits

/- # A degree-one prime under a fixed prime of any prescribed automorphism -/

namespace TameUnits
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem norm_eq_under_prime {w: PrimeOf L} (hw: w.asIdeal.absNorm.Prime) :
    (below K w).asIdeal.absNorm = w.asIdeal.absNorm:=by
  let v:=below K w
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ rfl
  have he:=Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  exact ((Nat.dvd_prime hw).mp ((dvd_pow_self v.asIdeal.absNorm (w.asIdeal.inertiaDeg_pos (𝓞 K)).ne').trans he.dvd)).resolve_left
    (SunPrimeIdeal.prime_norm_gt_one K v).ne'

theorem below_tower (F: Type) [Field F] [NumberField F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] (w: PrimeOf L): below K (below F w) = below K w:=by
  apply HeightOneSpectrum.ext
  exact Ideal.under_under _

theorem fixed_prime [IsGalois K L] (σ: Gal(L/K)) (bad: Finset ℕ) :
    ∃ w: PrimeOf L,(below K w).asIdeal.absNorm.Prime ∧
      (below K w).asIdeal.absNorm ∉ bad ∧ σ • w.asIdeal = w.asIdeal:=by
  let H:=Subgroup.zpowers σ
  let F:=IntermediateField.fixedField H
  let e: H ≃* Gal(L/F):=IntermediateField.subgroupEquivAlgEquiv H
  let: NumberField F:=NumberField.of_module_finite K F
  let: IsCyclic Gal(L/F):=isCyclic_of_surjective e e.surjective
  let: IsGalois F L:=IsGalois.tower_top_of_isGalois K F L
  obtain ⟨w,hp,hb,hS⟩:=cyclic_prime F L bad
  have he: (below K w).asIdeal.absNorm = (below F w).asIdeal.absNorm:=by
    rw [← below_tower (K:=K) F w]
    exact norm_eq_under_prime hp
  refine ⟨w,he ▸ hp,he ▸ hb,?_⟩
  let g: H:=⟨σ,Subgroup.mem_zpowers σ⟩
  have hsmul (a: 𝓞 L): σ⁻¹ • a = (e g)⁻¹ • a:=by
    apply Subtype.ext
    rfl
  apply Eq.trans _ (hS (e g))
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,Ideal.mem_pointwise_smul_iff_inv_smul_mem,hsmul]

theorem fixed_away [IsGalois K L] (σ: Gal(L/K)) (S: Set (PrimeOf K)) [Finite S] :
    ∃ w: PrimeOf L,(below K w).asIdeal.absNorm.Prime ∧
      below K w ∉ S ∧ σ • w.asIdeal = w.asIdeal:=by
  classical
  let bad:=(Set.toFinite S).toFinset.image fun v => v.asIdeal.absNorm
  obtain ⟨w,hp,hb,hs⟩:=fixed_prime σ bad
  exact ⟨w,hp,fun h => hb (Finset.mem_image.mpr ⟨_,(Set.toFinite S).mem_toFinset.mpr h,rfl⟩),hs⟩

end TameUnits

/- # Locally trivial radicals are fixed by the decomposition group -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {v: PrimeOf K} {w: PrimeOf L}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p) {y: L}

include hz in
theorem fixed_of_local {a: Kˣ} (hw: below K w = v)
    (ha: a ∈ localPowers v p) (hroot: y^p = algebraMap K L (a: K))
    {g: Gal(L/K)} (hg: g • w.asIdeal = w.asIdeal): g y = y:=by
  obtain ⟨z,hz'⟩:=(local_iff v p a).mp ha
  have he' : (y / algebraMap K L (z: K)) ^ p = algebraMap K L (↑(a/z^p): K):=by
    rw [div_pow,hroot,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,map_div₀,map_pow]
  have h:=near_one_fixed hz he' hw hz' hg
  rw [map_div₀,g.commutes] at h
  exact (div_left_inj' ((map_ne_zero (algebraMap K L)).mpr z.ne_zero)).mp h

end TameUnits

/- # Detection by prime residues,with splitting in an additional field -/

namespace TameUnits
open NumberField IsDedekindDomain TameRadicals
open scoped Pointwise
variable {K F: Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {S: Set (PrimeOf K)} [Finite S] {p: ℕ} [hp: Fact p.Prime]
    {ζ: K} (hz: IsPrimitiveRoot ζ p) (hw: Wild p ⊆ S)

def TrivialOver (F: Type) [Field F] [Algebra K F] (f: DualUnits p S): Prop:=
  ∀ (a: S.unit K) (y: F),y^p = algebraMap K F (a.val: K) → f (cls p a) = 0

include hz hw in
theorem prime_overfield {f: DualUnits p S} (hc: TrivialOver F f) (bad: Finset ℕ) :
    ∃ w: PrimeOf F,w.asIdeal.absNorm.Prime ∧ w.asIdeal.absNorm ∉ bad ∧
      below K w ∉ S ∧ ∀ a: S.unit K,primeLog hz S (below K w) a = 1 → f (cls p a) = 0:=by
  classical
  let: Finite (Classes p (↥(S.unit K))):=finite_units
  let u: S.unit K →* Fˣ:=(up K F).comp (S.unit K).subtype
  obtain ⟨L,_,_,_,_,_,hL⟩:=enclose_all (p:=p) u
  let: IsGalois F L:=IsGalois.tower_top_of_isGalois ℚ F L
  let: Algebra K L:=Algebra.compHom L (algebraMap K F)
  let: IsScalarTower K F L:=IsScalarTower.of_compHom _ _ _
  have hz' :=hz.map_of_injective (algebraMap K F).injective
  obtain ⟨σ,hσ⟩:=TameRadicals.prescribe hz' u hL f hc
  let extra:=(Set.toFinite S).toFinset.image fun v => v.asIdeal.absNorm
  obtain ⟨w,hp',hb,he⟩:=fixed_prime σ (bad ∪ extra)
  let v:=below F w
  have hv: below K v ∉ S:=fun h => hb (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨below K v,(Set.toFinite S).mem_toFinset.mpr h,norm_eq_under_prime hp'⟩))
  refine ⟨v,hp',fun h => hb (Finset.mem_union_left _ h),hv,?_⟩
  intro a ha
  obtain ⟨y,hy⟩:=hL a
  have ht: (below K v).valuation K (p: K) = 1:=by by_contra e; exact hv (hw e)
  have hloc:=(log_iff hz ht (ord_criterion.mp a.property _ hv)).mp ha
  let g:=σ.restrictScalars K
  have hg: g • w.asIdeal = w.asIdeal:=by
    apply Eq.trans _ he
    ext t
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  have hy' : y^p = algebraMap K L (a.val: K):=hy
  exact (rotate_zero hz' u hσ hy).mp
    (fixed_of_local hz (below_tower (K:=K) F w).symm hloc hy' hg)

include hw in
theorem detects: Detects hz S:=by
  intro f _
  have ht: TrivialOver K f:=by
    intro a y hy
    rw [Algebra.algebraMap_self_apply] at hy
    have hn: y ≠ 0:=by
      intro e
      apply a.val.ne_zero
      rw [← hy,e,zero_pow hp.out.ne_zero]
    let z:=Units.mk0 y hn
    have hz' : z^p = a.val:=Units.ext hy
    have hm: z^p ∈ S.unit K:=hz' ▸ a.property
    have ha: cls p a = 0:=(cls_eq_zero _ _).mpr ⟨⟨z,mem_of_pow_mem S hm⟩,Subtype.ext hz'⟩
    rw [ha,map_zero]
  obtain ⟨v,_,_,hv,he⟩:=prime_overfield hz hw ht ∅
  exact ⟨_,hv,he⟩

theorem power_pairing [IsTotallyComplex K] (hs: PrincipalOutside S) (hw: Wild p ⊆ S)
    (hr: 3 ≤ RamificationRank.rank (S.unit K) + 1): ∃ T: Pairing p S,IsPairing hz S T:=
  pairing_of_detection hz hs hw hr (detects hz hw)

end TameUnits

/- # One-prime representatives of compatible local power classes -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {S: Set (PrimeOf K)} {p: ℕ} [hp: Fact p.Prime]
    {ζ: K} (hz: IsPrimitiveRoot ζ p) {T: Pairing p S}

omit hp in
theorem adjust_profile {D: Profiles S p} {x: Kˣ}
    (he: (D: Deficit S p) = classMap S p x) :
    ∃ y: Kˣ,profile S p y = D ∧ ∀ v ∉ S,ord v y = ord v x:=by
  have h: D / profile S p x ∈ unitImage S p:=by
    rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_div]
    exact div_eq_one.mpr he
  obtain ⟨a,ha⟩:=h
  refine ⟨a.val*x,?_,fun v hv => ?_⟩
  · rw [map_mul]
    change unitProfile S p a * profile S p x = D
    rw [ha,div_mul_cancel]
  · rw [ord_mul,ord_criterion.mp a.property v hv,zero_add]

theorem zero_profile {D: Profiles S p} (he: T (Additive.ofMul (D: Deficit S p)) = 0) :
    ∃ a: S.unit K,unitProfile S p a = D:=by
  change D ∈ unitImage S p
  apply (QuotientGroup.eq_one_iff D).mp
  apply Additive.ofMul.injective
  apply T.injective
  rw [he,ofMul_one,map_zero]

variable [Finite S] (hw: Wild p ⊆ S)

include hz hw in
theorem direction_overfield {f: DualUnits p S} (hc: TrivialOver F f)
    (hf: f ≠ 0) (bad: Finset ℕ) :
    ∃ w: PrimeOf F,w.asIdeal.absNorm.Prime ∧ w.asIdeal.absNorm ∉ bad ∧
      below K w ∉ S ∧ ∃ s: ZMod p,s ≠ 0 ∧ direction hz S (below K w) = s • f:=by
  obtain ⟨w,hw',hb,hv,he⟩:=prime_overfield hz hw hc bad
  refine ⟨w,hw',hb,hv,is_multiple hf ?_⟩
  intro a ha
  obtain ⟨b,rfl⟩:=cls_surj p a
  exact he b ha

include hw in
theorem ray_prime_direction (hs: PrincipalOutside S) (hT: IsPairing hz S T)
    {D: Profiles S p} (hc: TrivialOver F (T (Additive.ofMul (D: Deficit S p))))
    (hf: T (Additive.ofMul (D: Deficit S p)) ≠ 0) (bad: Finset ℕ) :
    ∃ w: PrimeOf F,w.asIdeal.absNorm.Prime ∧ w.asIdeal.absNorm ∉ bad ∧
      below K w ∉ S ∧ (∃ d: ZMod p,d ≠ 0 ∧ direction hz S (below K w) =
        d • T (Additive.ofMul (D: Deficit S p))) ∧ ∃ (x: Kˣ) (n: ℕ),0 < n ∧ n < p ∧ profile S p x = D ∧
        ord (below K w) x = n ∧ ∀ u ∉ S,u ≠ below K w → ord u x = 0:=by
  obtain ⟨w,hw',hb,hv,d,hd,he⟩:=direction_overfield hz hw hc hf bad
  let v:=below K w
  obtain ⟨c,hc',he'⟩:=hT _ hv (he.symm ▸ smul_ne_zero hd hf)
  let t:=(c*d)⁻¹
  have ht: t ≠ 0:=inv_ne_zero (mul_ne_zero hc' hd)
  have hn: 0 < t.val:=Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero t).mp ht)
  have hx: (D: Deficit S p) = classMap S p (generatorAt S v ^ t.val):=by
    apply Additive.ofMul.injective
    apply T.injective
    rw [map_pow,ofMul_pow,← Nat.cast_smul_eq_nsmul (R:=ZMod p),ZMod.natCast_zmod_val,
      map_smul,← primeClass,he',he,smul_smul,smul_smul]
    rw [show t*c*d = 1 by rw [mul_assoc,inv_mul_cancel₀ (mul_ne_zero hc' hd)],one_smul]
  obtain ⟨x,hx,ho⟩:=adjust_profile hx
  refine ⟨w,hw',hb,hv,⟨d,hd,he⟩,x,t.val,hn,t.val_lt,hx,?_,fun u hu hne => ?_⟩
  · rw [ho _ hv,ord_pow,(gen_valuation hs hv).1,mul_one]
  · rw [ho _ hu,ord_pow,(gen_valuation hs hv).2 u hu hne,mul_zero]

include hw in
theorem ray_prime (hs: PrincipalOutside S) (hT: IsPairing hz S T)
    {D: Profiles S p} (hc: TrivialOver F (T (Additive.ofMul (D: Deficit S p))))
    (hf: T (Additive.ofMul (D: Deficit S p)) ≠ 0) (bad: Finset ℕ) :
    ∃ w: PrimeOf F,w.asIdeal.absNorm.Prime ∧ w.asIdeal.absNorm ∉ bad ∧
      below K w ∉ S ∧ ∃ (x: Kˣ) (n: ℕ),0 < n ∧ n < p ∧ profile S p x = D ∧
        ord (below K w) x = n ∧ ∀ u ∉ S,u ≠ below K w → ord u x = 0:=by
  obtain ⟨w,hw',hb,hv,_,he⟩:=ray_prime_direction hz hw hs hT hc hf bad
  exact ⟨w,hw',hb,hv,he⟩

end TameUnits

/- # A common scalar from proportionality on nonzero images -/

namespace TameUnits
variable {A B: Type} [Group A] {p: ℕ} [Fact p.Prime]

theorem proportional (H: Subgroup A) (F G: A → B → ZMod p)
    (hf: ∀ x y: A,∀ (n: ZMod p) b,F (x/y^n.val) b = F x b - n * F y b)
    (hg: ∀ x y: A,∀ (n: ZMod p) b,G (x/y^n.val) b = G x b - n * G y b)
    (h: ∀ x ∈ H,(∃ b,G x b ≠ 0) → ∃ c: ZMod p,c ≠ 0 ∧ ∀ b,F x b = c * G x b)
    {y: A} (hy: y ∈ H) {a: B} (ha: G y a ≠ 0) :
    ∃ c: ZMod p,c ≠ 0 ∧ ∀ x ∈ H,∀ b,F x b = c * G x b:=by
  obtain ⟨c,hc,he⟩:=h y hy ⟨a,ha⟩
  have hfa: F y a ≠ 0:=(he a).symm ▸ mul_ne_zero hc ha
  have factor (x: A) (hx: x ∈ H): F x a = c * G x a:=by
    let n:=F x a / F y a
    have hn: F x a = n * F y a:=(div_mul_cancel₀ _ hfa).symm
    have hn' : G x a = n * G y a:=by
      by_contra hne
      have hu: G (x/y^n.val) a ≠ 0:=by rw [hg]; exact sub_ne_zero.mpr hne
      obtain ⟨d,hd,hde⟩:=h _ (H.div_mem hx (H.pow_mem hy _)) ⟨a,hu⟩
      exact (mul_ne_zero hd hu) (by rw [← hde,hf,sub_eq_zero]; exact hn)
    rw [hn,hn',he,mul_left_comm]
  have total (x: A) (hx: x ∈ H) (hn: G x a ≠ 0) (b: B): F x b = c * G x b:=by
    obtain ⟨d,_,hd⟩:=h _ hx ⟨a,hn⟩
    rw [hd,mul_right_cancel₀ hn ((hd a).symm.trans (factor _ hx))]
  refine ⟨c,hc,fun x hx b => ?_⟩
  by_cases hn: G x a = 0
  · have hn' : G (x/y^(1: ZMod p).val) a ≠ 0:=by rw [hg,hn,one_mul,zero_sub]; exact neg_ne_zero.mpr ha
    have hu:=total _ (H.div_mem hx (H.pow_mem hy _)) hn' b
    rw [hf,hg,one_mul,one_mul,he,mul_sub] at hu
    exact sub_left_inj.mp hu
  · exact total _ hx hn b

end TameUnits

/- # Power pairings at admissible sets of primes -/

namespace TameUnits
open Module RamificationRank NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] {S U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}

theorem trivial_self (f: DualUnits p S): TrivialOver K f:=by
  intro a y hy
  rw [Algebra.algebraMap_self_apply] at hy
  have hn: y ≠ 0:=by
    intro e
    apply a.val.ne_zero
    rw [← hy,e,zero_pow hp.out.ne_zero]
  let z:=Units.mk0 y hn
  have hz' : z^p = a.val:=Units.ext hy
  have hm: z^p ∈ S.unit K:=hz' ▸ a.property
  have ha: cls p a = 0:=(cls_eq_zero _ _).mpr ⟨⟨z,mem_of_pow_mem S hm⟩,Subtype.ext hz'⟩
  rw [ha,map_zero]

noncomputable def enlarge (h: S ⊆ U): S.unit K →* U.unit K:=
  Subgroup.inclusion (Set.unit_mono h)

def extraUnits (S U: Set (PrimeOf K)): Subgroup Kˣ where
  carrier:={x | ∀ v ∈ U,v ∉ S → ord v x = 0}
  one_mem' :=by intro v _ _; simp
  mul_mem' :=by
    intro x y hx hy v hv h
    rw [ord_mul,hx v hv h,hy v hv h,zero_add]
  inv_mem' :=by
    intro x hx v hv h
    rw [← one_div,ord_div,hx v hv h]; simp

structure Frame (hz: IsPrimitiveRoot ζ p) (S: Set (PrimeOf K)) where
  hs: PrincipalOutside S
  hw: Wild p ⊆ S
  hr: 3 ≤ rank (S.unit K) + 1
  T: Pairing p S
  pairs: IsPairing hz S T

namespace Frame
variable (A: Frame hz S)

include A in
theorem tame {v: PrimeOf K} (hv: v ∉ S): v.valuation K (p: K) = 1:=by
  by_contra h
  exact hv (A.hw h)

noncomputable def symbol (D: Profiles S p): DualUnits p S:=
  A.T (Additive.ofMul (D: Deficit S p))

noncomputable def value (x: Kˣ) (a: S.unit K): ZMod p:=
  A.symbol (profile S p x) (cls p a)

theorem value_def (x: Kˣ) (a: S.unit K) :
    A.value x a = A.T (Additive.ofMul (classMap S p x)) (cls p a):=rfl

theorem sub_pow (x y: Kˣ) (n: ZMod p) (a: S.unit K) :
    A.value (x/y^n.val) a = A.value x a - n * A.value y a:=by
  rw [value_def,map_div,map_pow,ofMul_div,ofMul_pow,← Nat.cast_smul_eq_nsmul (R:=ZMod p),
    ZMod.natCast_zmod_val,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
  rfl

theorem single {x: Kˣ} {v: PrimeOf K} (hv: v ∉ S) {n: ℕ} (hn: 0 < n)
    (hlt: n < p) (hx: ord v x = n) (he: ∀ w ∉ S,w ≠ v → ord w x = 0)
    (hd: direction hz S v ≠ 0) :
    ∃ c: ZMod p,c ≠ 0 ∧ ∀ a,A.value x a = c * (residueLog hz v a.val).toAdd:=by
  obtain ⟨c,hc,hc'⟩:=A.pairs _ hv hd
  have hg:=gen_valuation A.hs hv
  have hn' : (n: ZMod p) ≠ 0:=by
    intro h
    have h' :=congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at h'
    exact hn.ne' h'
  have hd' : classMap S p x = primeClass S p v ^ n:=by
    rw [primeClass,← map_pow]
    apply class_congr
    intro w hw
    by_cases h: w = v
    · rw [h,hx,ord_pow,hg.1,mul_one]
    · rw [he w hw h,ord_pow,hg.2 w hw h,mul_zero]
  refine ⟨n*c,mul_ne_zero hn' hc,fun a => ?_⟩
  rw [value_def,hd',ofMul_pow,← Nat.cast_smul_eq_nsmul (R:=ZMod p),map_smul,hc',smul_smul]
  rfl

variable [Finite S]

include A in
theorem extend [Finite U] [IsTotallyComplex K] (h: S ⊆ U): Nonempty (Frame hz U):=by
  let: Fintype S:=Fintype.ofFinite _
  let: Fintype U:=Fintype.ofFinite _
  have hn: 3 ≤ rank (U.unit K) + 1:=by
    have hl:=A.hr
    have hc:=Fintype.card_le_of_injective _ (Set.inclusion_injective h)
    rw [rank_units] at hl ⊢
    omega
  obtain ⟨T,hT⟩:=power_pairing hz (A.hs.mono h) (A.hw.trans h) hn
  exact ⟨A.hs.mono h,A.hw.trans h,hn,T,hT⟩

end Frame
end TameUnits

/- # Expanding power classes in the primes dividing their representatives -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] {S U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime]

omit hp in
theorem local_ord {v: PrimeOf K} {x: Kˣ} (h: x ∈ localPowers v p) :
    (p: ℤ) ∣ ord v x:=by
  rw [localPowers,Subgroup.mem_sup] at h
  obtain ⟨_,⟨a,rfl⟩,b,hb,rfl⟩:=h
  have he:=(ord_zero_iff _ _).mpr ((atUnit_iff _ _).mp (near_le_unit _ _ hb))
  change (p: ℤ) ∣ ord v (a^p*b)
  rw [ord_mul,he,add_zero,ord_pow]
  exact dvd_mul_right _ _

theorem expansion (hs: PrincipalOutside S) (x: Kˣ) {B: Finset (PrimeOf K)}
    (ho: ∀ v ∈ B,v ∉ S) (hb: ∀ v ∉ S,ord v x ≠ 0 → v ∈ B) :
    classMap S p x = ∏ v ∈ B,primeClass S p v ^ (ord v x):=by
  classical
  unfold primeClass
  simp only [← map_zpow,← map_prod]
  apply class_congr
  intro w hw
  rw [ord_prod]
  symm
  rw [Finset.sum_eq_single w]
  · rw [ord_zpow,(gen_valuation hs hw).1,mul_one]
  · intro v hv hne
    rw [ord_zpow,(gen_valuation hs (ho v hv)).2 w hw (Ne.symm hne),mul_zero]
  · intro h
    rw [ord_zpow,show ord w x = 0 by by_contra hn; exact h (hb w hw hn),zero_mul]

theorem class_of_divisible (hs: PrincipalOutside S) {x: Kˣ}
    (h: ∀ v ∉ S,(p: ℤ) ∣ ord v x): classMap S p x = 1:=by
  classical
  have hB: ({v | ord v x ≠ 0} \ S).Finite:=(ord_support x).sdiff
  let B:=hB.toFinset
  rw [expansion hs x (B:=B) (fun v hv => (hB.mem_toFinset.mp hv).2)
    (fun v hv hne => hB.mem_toFinset.mpr ⟨hne,hv⟩)]
  refine Finset.prod_eq_one fun v hv => ?_
  obtain ⟨m,hm⟩:=h v (hB.mem_toFinset.mp hv).2
  rw [hm,zpow_mul,zpow_natCast,deficit_pow,one_zpow]

theorem class_single (hs: PrincipalOutside S) {v: PrimeOf K} (hv: v ∉ S)
    {x: Kˣ} {n: ℕ} (hx: ord v x = n) (he: ∀ w ∉ S,w ≠ v → (p: ℤ) ∣ ord w x) :
    classMap S p x = primeClass S p v ^ n:=by
  rw [primeClass,← map_pow,← div_eq_one,← map_div]
  apply class_of_divisible hs
  intro w hw
  rw [ord_div,ord_pow]
  by_cases h: w = v
  · rw [h,(gen_valuation hs hv).1,mul_one,hx,sub_self]
    exact dvd_zero _
  rw [(gen_valuation hs hv).2 _ hw h,mul_zero,sub_zero]
  exact he w hw h

omit hp in
theorem profile_restrict (h: S ⊆ U) {x y: Kˣ} (he: profile U p x = profile U p y) :
    profile S p x = profile S p y:=
  funext fun v => congrFun he (Set.inclusion h v)

end TameUnits

/- # Restriction of power symbols on classes of order zero at the added primes -/

namespace TameUnits.Frame
open Module RamificationRank NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] {S U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}
    (A: Frame hz S) (B: Frame hz U) (h: S ⊆ U)

theorem direction_ne {v: PrimeOf K} {a: S.unit K} (ha: (residueLog hz v a.val).toAdd ≠ 0) :
    direction hz S v ≠ 0:=by
  intro he
  apply ha
  exact DFunLike.congr_fun he (cls p a)

theorem direction_witness {f: DualUnits p S} (hf: f ≠ 0) :
    ∃ a: S.unit K,f (cls p a) ≠ 0:=by
  by_contra! he
  apply hf
  ext x
  obtain ⟨a,rfl⟩:=cls_surj p x
  exact he a

variable [Finite U]

include A in
theorem proportional_value (x: Kˣ) (hx: x ∈ extraUnits S U)
    (hh: ∃ a: S.unit K,B.value x (enlarge h a) ≠ 0) :
    ∃ c: ZMod p,c ≠ 0 ∧ ∀ a,A.value x a = c * B.value x (enlarge h a):=by
  obtain ⟨a,ha⟩:=hh
  have hf: B.symbol (profile U p x) ≠ 0:=by
    intro he
    exact ha (DFunLike.congr_fun he _)
  obtain ⟨w,_,_,hv,⟨d,hd,he⟩,y,n,hn,hlt,hxy,hy,ho⟩:=
    ray_prime_direction hz B.hw B.hs B.pairs (trivial_self _) hf ∅
  let v:=below K w
  have hv' : v ∉ S:=mt (@h _) hv
  have hb (a: S.unit K): (residueLog hz v a.val).toAdd = d * B.value x (enlarge h a):=
    DFunLike.congr_fun he (cls p (enlarge h a))
  have hne:=direction_ne (v:=v) (hz:=hz) (a:=a)
    (by rw [hb]; exact mul_ne_zero hd ha)
  obtain ⟨c,hc,ht⟩:=A.pairs _ hv' hne
  have hd' : classMap S p y = primeClass S p v ^ n:=by
    apply class_single A.hs hv' hy
    intro u hu hne'
    by_cases hU: u ∈ U
    · have hl: y/x ∈ localPowers u p:=by
        apply (profile_zero U p _).mp _ _ hU
        rw [map_div,div_eq_one]; exact hxy
      have hdv:=local_ord hl
      rwa [ord_div,show ord u x = 0 from hx u hU hu,sub_zero] at hdv
    rw [ho _ hU hne']
    exact dvd_zero _
  have hnc: (n: ZMod p) ≠ 0:=by
    intro e
    have h' :=congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at h'
    exact hn.ne' h'
  refine ⟨n*c*d,mul_ne_zero (mul_ne_zero hnc hc) hd,fun b => ?_⟩
  have hxy' : A.value x b = A.value y b:=by rw [value,← profile_restrict h hxy]; rfl
  rw [hxy',value_def,hd',ofMul_pow,← Nat.cast_smul_eq_nsmul (R:=ZMod p),
    map_smul,ht,smul_smul,LinearMap.smul_apply,smul_eq_mul]
  change n*c*(residueLog hz v b.val).toAdd = _
  simp only [hb,mul_assoc]

variable [Finite S]

include A in
theorem fresh_direction (U: Set (PrimeOf K)) [Finite U] :
    ∃ v ∉ U,∃ a: S.unit K,(residueLog hz v a.val).toAdd ≠ 0:=by
  classical
  let: Finite (Classes p (↥(S.unit K))):=finite_units
  have: Nontrivial (DualUnits p S):=(finrank_pos_iff (R:=ZMod p)).mp
    (by rw [chr_dimension hz]; exact Nat.succ_pos _)
  obtain ⟨f,hf⟩:=exists_ne (0: DualUnits p S)
  let bad:=(Set.toFinite U).toFinset.image fun v => v.asIdeal.absNorm
  obtain ⟨w,hw,hb,_,d,hd,he⟩:=direction_overfield hz A.hw (trivial_self f) hf bad
  have hn: direction hz S (below K w) ≠ 0:=by rw [he]; exact smul_ne_zero hd hf
  obtain ⟨a,ha⟩:=direction_witness hn
  exact ⟨_,fun h => hb (Finset.mem_image.mpr
    ⟨_,(Set.toFinite U).mem_toFinset.mpr h,norm_eq_under_prime hw⟩),a,ha⟩

theorem compatible :
    ∃ c: ZMod p,c ≠ 0 ∧ ∀ x ∈ extraUnits S U,∀ a: S.unit K,
      A.value x a = c * B.value x (enlarge h a):=by
  obtain ⟨v,hv,a,ha⟩:=A.fresh_direction U
  have hv' : v ∉ S:=mt (@h _) hv
  let x:=generatorAt S v
  have hg:=gen_valuation A.hs hv'
  have hx: x ∈ extraUnits S U:=fun w hw hw' => hg.2 w hw' (by rintro rfl; contradiction)
  have hcl: classMap U p x = primeClass U p v:=by
    apply class_congr
    intro u hu
    by_cases e: u = v
    · rw [e,(gen_valuation B.hs hv).1]; exact hg.1
    rw [show ord u x = 0 from hg.2 u (mt (@h _) hu) e,(gen_valuation B.hs hv).2 u hu e]
  have hn:=direction_ne (v:=v) (hz:=hz) (a:=enlarge h a) ha
  obtain ⟨c,hc,he⟩:=B.pairs _ hv hn
  have he' : B.value x (enlarge h a) = c*(residueLog hz v a.val).toAdd:=
    by rw [value_def,hcl]; exact DFunLike.congr_fun he (cls p (enlarge h a))
  refine proportional _ A.value (fun x a => B.value x (enlarge h a)) A.sub_pow
    (fun x y n a => B.sub_pow x y n _) (A.proportional_value B h) hx (a:=a) ?_
  rw [he']
  exact mul_ne_zero hc ha

end TameUnits.Frame

/- # The symbol formula including primes with trivial character -/

namespace TameUnits
open Module RamificationRank NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] {S U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}

theorem nonpower_at (hz: IsPrimitiveRoot ζ p) {v: PrimeOf K} (hv: v.valuation K (p: K) = 1) :
    ∃ x: Kˣ,ord v x = 0 ∧ (residueLog hz v x).toAdd ≠ 0:=by
  obtain ⟨e,he,he'⟩:=prime_char (shortQuot v 0) (short_card hz hv)
  obtain ⟨b,hb⟩:=he (Multiplicative.ofAdd 1)
  obtain ⟨x,rfl⟩:=QuotientGroup.mk_surjective b
  have ho:=(ord_zero_iff _ _).mpr ((atUnit_iff _ _).mp x.property)
  refine ⟨x.val,ho,fun h => one_ne_zero (α:=ZMod p) ?_⟩
  have he'' :=(he' (x: shortQuot v 0)).mpr ((short_iff hv x).mpr ((log_iff hz hv ho).mp h))
  exact congrArg Multiplicative.toAdd (hb.symm.trans he'')

theorem gen_change (hs: PrincipalOutside S) (h: S ⊆ U) {v: PrimeOf K} (hv: v ∉ U) :
    generatorAt S v ∈ extraUnits S U ∧ classMap U p (generatorAt S v) = primeClass U p v:=by
  have hg:=gen_valuation hs (mt (@h _) hv)
  have hu:=gen_valuation (hs.mono h) hv
  refine ⟨fun w hw hw' => hg.2 w hw' (by rintro rfl; contradiction),class_congr ?_⟩
  intro u he
  by_cases e: u = v
  · rw [e,hg.1,hu.1]
  rw [hg.2 _ (mt (@h _) he) e,hu.2 _ he e]

namespace Frame
variable (A: Frame hz S) [Finite S] [IsTotallyComplex K]

theorem all_primes {v: PrimeOf K} (hv: v ∉ S) :
    ∃ c: ZMod p,c ≠ 0 ∧ A.T (Additive.ofMul (primeClass S p v)) = c • direction hz S v:=by
  obtain ⟨x,hx,hx'⟩:=nonpower_at hz (A.tame hv)
  let U:=S ∪ {w: PrimeOf K | ord w x ≠ 0}
  have h: S ⊆ U:=Set.subset_union_left
  let: Finite U:=(Set.toFinite S).union (ord_support x)
  have hv' : v ∉ U:=fun he => he.elim hv (fun hn => hn hx)
  have hxU: x ∈ U.unit K:=ord_criterion.mpr (fun w hw => by
    by_contra hn
    exact hw (Or.inr hn))
  obtain ⟨B⟩:=A.extend h
  have hd:=direction_ne (hz:=hz) (a:=(⟨x,hxU⟩: U.unit K)) (v:=v) hx'
  obtain ⟨c,hc,he⟩:=B.pairs _ hv' hd
  obtain ⟨d,hd',hr⟩:=A.compatible B h
  obtain ⟨hg,hg'⟩:=gen_change (p:=p) A.hs h hv'
  refine ⟨d*c,mul_ne_zero hd' hc,?_⟩
  ext u
  obtain ⟨a,rfl⟩:=cls_surj p u
  have hm:=hr _ hg a
  rw [value_def,value_def,hg',he,LinearMap.smul_apply,smul_eq_mul,← mul_assoc] at hm
  exact hm

noncomputable def weight (v: PrimeOf K): ZMod p:=by
  classical
  exact if h: v ∉ S then (A.all_primes h).choose else 1

theorem weight_ne (v: PrimeOf K): A.weight v ≠ 0:=by
  unfold weight
  split
  · exact (A.all_primes ‹_›).choose_spec.1
  · exact one_ne_zero

theorem weighted {v: PrimeOf K} (hv: v ∉ S) (a: S.unit K) :
    A.value (generatorAt S v) a = A.weight v * (residueLog hz v a.val).toAdd:=by
  rw [weight,dif_pos hv]
  exact DFunLike.congr_fun (A.all_primes hv).choose_spec.2 (cls p a)

theorem prime_sum (x: Kˣ) (a: S.unit K) {B: Finset (PrimeOf K)}
    (ho: ∀ v ∈ B,v ∉ S) (hb: ∀ v ∉ S,ord v x ≠ 0 → v ∈ B) :
    A.value x a = ∑ v ∈ B,(ord v x: ZMod p) * (A.weight v * (residueLog hz v a.val).toAdd):=by
  rw [value_def,expansion A.hs x ho hb,ofMul_prod,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ofMul_zpow,map_zsmul,LinearMap.smul_apply,← A.weighted (ho v hv) a,value_def,
    zsmul_eq_mul]
  rfl

end Frame
end TameUnits

/- # Single-prime components of local profiles -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] {S U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p} {v: PrimeOf K}

noncomputable def slot (U: Set (PrimeOf K)) (p: ℕ) (v: PrimeOf K) :
    Kˣ →* Profiles U p:=by
  classical
  exact {
    toFun x:=fun u => if u.val = v then (x: LocalClass u.val p) else 1
    map_one' :=funext fun u => by split <;> rfl
    map_mul' x y:=funext fun u => by
      change (if u.val = v then (↑(x*y): LocalClass u.val p) else 1) =
        (if u.val = v then (x: LocalClass u.val p) else 1) *
        (if u.val = v then (y: LocalClass u.val p) else 1)
      split
      · rfl
      · exact (one_mul (1: LocalClass u.val p)).symm }

omit hp in
theorem slot_at (x: Kˣ) (hv: v ∈ U) :
    slot U p v x ⟨v,hv⟩ = (x: LocalClass v p):=by
  classical
  change (if v = v then (x: LocalClass v p) else 1) = _
  rw [if_pos rfl]

omit hp in
theorem slot_other (x: Kˣ) {u: U} (hu: u.val ≠ v) :
    slot U p v x u = (1: LocalClass u.val p):=by
  classical
  change (if u.val = v then (x: LocalClass u.val p) else 1) = _
  rw [if_neg hu]

omit hp in
theorem slot_zero {x: Kˣ} (hx: x ∈ localPowers v p): slot U p v x = 1:=by
  funext u
  by_cases h: u.val = v
  · obtain ⟨u,hu⟩:=u
    change u = v at h
    subst u
    exact (slot_at x hu).trans ((QuotientGroup.eq_one_iff _).mpr hx)
  exact slot_other x h

omit hp in
theorem restrict_slot (h: S ⊆ U) (hv: v ∉ S) {x y: Kˣ}
    (he: profile U p y = slot U p v x): profile S p y = 1:=by
  funext i
  exact (congrFun he (Set.inclusion h i)).trans
    (slot_other x (fun e => hv (e ▸ (show i.val ∈ S from i.property))))

namespace Frame
variable (A: Frame hz S) (B: Frame hz U) [Finite U]
include B in
theorem represent (D: Profiles U p): ∃ y: Kˣ,profile U p y = D:=by
  by_cases hf: B.symbol D = 0
  · obtain ⟨a,ha⟩:=zero_profile hf
    exact ⟨a.val,ha⟩
  obtain ⟨w,_,_,_,y,_,_,_,hy,_⟩:=ray_prime hz B.hw B.hs B.pairs (trivial_self _) hf ∅
  exact ⟨y,hy⟩

omit [Finite U] in
theorem symbol_one: B.symbol 1 = 0:=by
  rw [symbol,QuotientGroup.mk_one,ofMul_one,map_zero]

omit [Finite U] in
theorem symbol_add (D E: Profiles U p): B.symbol (D*E) = B.symbol D + B.symbol E:=by
  rw [symbol,QuotientGroup.mk_mul,ofMul_mul,map_add]; rfl

include B in
theorem value_slot (hv: v ∈ U) {x: Kˣ} (hx: ord v x = 0) :
    ∃ y: Kˣ,profile U p y = slot U p v x ∧ ord v y = 0:=by
  obtain ⟨y,he⟩:=B.represent (slot U p v x)
  have hloc: y/x ∈ localPowers v p:=
    QuotientGroup.eq_iff_div_mem.mp ((congrFun he ⟨v,hv⟩).trans (slot_at x hv))
  have hd:=local_ord hloc
  rw [ord_div,hx,sub_zero] at hd
  obtain ⟨m,hm⟩:=hd
  obtain ⟨z,hz'⟩:=uniformizer v
  refine ⟨y/(z^m)^p,?_,?_⟩
  · rw [map_div,map_pow,profiles_pow,div_one,he]
  · rw [ord_div,ord_pow,ord_zpow,hz',mul_one,hm,sub_self]

end Frame
end TameUnits

/- # A nonzero local unit gives a functional on orders at that prime -/

namespace TameUnits.Frame
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] {S U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}
    (A: Frame hz S) (B: Frame hz U) (h: S ⊆ U)
    {v: PrimeOf K} (hv: v ∈ U) (ho: v ∉ S) (he: ∀ w ∈ U,w ∉ S → w = v)
    [Finite U] [Finite S]

include A h hv ho he in
theorem slot_kills {x: Kˣ} (hx: ord v x = 0) {a: U.unit K} (ha: ord v a.val = 0) :
    B.symbol (slot U p v x) (cls p a) = 0:=by
  obtain ⟨c,hc,hm⟩:=A.compatible B h
  obtain ⟨y,hy,hy'⟩:=B.value_slot hv hx
  have hu: a.val ∈ S.unit K:=ord_criterion.mpr fun w hw => by
    by_cases h' : w ∈ U
    · rw [he _ h' hw,ha]
    exact ord_criterion.mp a.property _ h'
  have hu' : y ∈ extraUnits S U:=fun w hw hw' => (he w hw hw').symm ▸ hy'
  have ha' :=hm _ hu' ⟨a.val,hu⟩
  rw [value,restrict_slot h ho hy,symbol_one,LinearMap.zero_apply,value,hy] at ha'
  exact (mul_eq_zero.mp ha'.symm).resolve_left hc

include A h hv ho he in
theorem slot_injective [IsTotallyComplex K] {x: Kˣ} (hx: ord v x = 0)
    (hn: (residueLog hz v x).toAdd ≠ 0) :
    B.symbol (slot U p v x) ≠ 0:=by
  intro hD
  obtain ⟨a,ha⟩:=zero_profile hD
  have ha' : profile U p a.val = slot U p v x:=ha
  have hloc: a.val/x ∈ localPowers v p:=
    QuotientGroup.eq_iff_div_mem.mp ((congrFun ha' ⟨v,hv⟩).trans (slot_at x hv))
  have hd:=local_ord hloc
  rw [ord_div,hx,sub_zero] at hd
  obtain ⟨m,hm⟩:=hd
  let b:=a.val/(generatorAt S v ^ m)^p
  have hb: b ∈ S.unit K:=by
    apply ord_criterion.mpr
    intro u hu
    unfold b
    rw [ord_div,ord_pow,ord_zpow]
    by_cases e: u = v
    · rw [e,(gen_valuation A.hs ho).1,mul_one,hm,sub_self]
    have h' : u ∉ U:=fun h' => e (he _ h' hu)
    rw [ord_criterion.mp a.property _ h',(gen_valuation A.hs ho).2 _ hu e,mul_zero,mul_zero,sub_zero]
  have hb' : profile U p b = slot U p v x:=by
    unfold b
    rw [map_div,map_pow,profiles_pow,div_one,ha']
  have hker: (⟨b,hb⟩: S.unit K) ∈ (unitProfile S p).ker:=restrict_slot h ho hb'
  rw [unit_kernel hz A.hs A.hw] at hker
  obtain ⟨z,hz'⟩:=hker
  have hr: z.val ^ p = b:=congrArg Subtype.val hz'
  have hd' : profile U p b = 1:=by rw [← hr,map_pow,profiles_pow]
  have hl: x ∈ localPowers v p:=by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [← slot_at x hv,← hb',hd']; rfl
  exact hn ((log_iff hz (A.tame ho) hx).mpr hl)

end TameUnits.Frame

/- # Formula for the component at an extra tame prime -/

namespace TameUnits.Frame
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] {S U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}
    (A: Frame hz S) (B: Frame hz U) (h: S ⊆ U)
    {v: PrimeOf K} (hv: v ∈ U) (ho: v ∉ S)

theorem slot_ratio {x y: Kˣ} (ht: v.valuation K (p: K) = 1)
    (hx: ord v x = 0) (hy: ord v y = 0) (hn: (residueLog hz v y).toAdd ≠ 0) :
    B.symbol (slot U p v x) =
      ((residueLog hz v x).toAdd / (residueLog hz v y).toAdd) • B.symbol (slot U p v y):=by
  let n:=(residueLog hz v x).toAdd / (residueLog hz v y).toAdd
  have hl: x/y^n.val ∈ localPowers v p:=by
    apply (log_iff hz ht (by rw [ord_div,ord_pow,hx,hy,mul_zero,sub_zero])).mp
    apply Multiplicative.toAdd.injective
    rw [map_div,map_pow,toAdd_div,toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,toAdd_one,sub_eq_zero]
    exact (div_mul_cancel₀ _ hn).symm
  have he: slot U p v x = slot U p v y ^ n.val:=by
    rw [← map_pow,← div_eq_one,← map_div]
    exact slot_zero hl
  rw [he,symbol,QuotientGroup.mk_pow,ofMul_pow,← Nat.cast_smul_eq_nsmul (R:=ZMod p),
    ZMod.natCast_zmod_val,map_smul]
  rfl

theorem linear_order {f: DualUnits p U} (he: ∀ a: U.unit K,ord v a.val = 0 → f (cls p a) = 0)
    {z: U.unit K} (hz' : ord v z.val = 1) (a: U.unit K) :
    f (cls p a) = (ord v a.val: ZMod p) * f (cls p z):=by
  have hm:=he (a/z^(ord v a.val)) (by
    change ord v (a.val/z.val^(ord v a.val)) = 0
    rw [ord_div,ord_zpow,hz',mul_one,sub_self])
  rw [cls,QuotientGroup.mk_div,QuotientGroup.mk_zpow,ofMul_div,ofMul_zpow,
    map_sub,map_zsmul,zsmul_eq_mul,sub_eq_zero] at hm
  exact hm

variable [Finite U] [Finite S] [IsTotallyComplex K]
include A h hv ho in
theorem slot_rule :
    ∃ d: ZMod p,d ≠ 0 ∧ ∀ x: Kˣ,ord v x = 0 → ∀ a: U.unit K,
      B.symbol (slot U p v x) (cls p a) = d * (residueLog hz v x).toAdd * (ord v a.val: ZMod p):=by
  classical
  let R:=U \ {v}
  have hs: S ⊆ R:=fun u hu => ⟨h hu,fun e => ho ((show u = v from e) ▸ hu)⟩
  have hr: R ⊆ U:=Set.sdiff_subset
  have hv' : v ∉ R:=fun hv => hv.2 rfl
  have he (w) (hw: w ∈ U) (h' : w ∉ R): w = v:=by
    by_contra hn
    exact h' ⟨hw,hn⟩
  let: Finite R:=(Set.toFinite U).subset hr
  obtain ⟨C⟩:=A.extend hs
  obtain ⟨y,hy,hn⟩:=nonpower_at hz (A.tame ho)
  have hy' :=C.slot_injective B hr hv hv' he hy hn
  let z: U.unit K:=⟨generatorAt S v,ord_criterion.mpr fun w hw =>
    (gen_valuation A.hs ho).2 _ (mt (@h w) hw) (by rintro rfl; contradiction)⟩
  have hz' : ord v z.val = 1:=(gen_valuation A.hs ho).1
  let f:=B.symbol (slot U p v y)
  have hf:=linear_order (f:=f) (fun _ ha => C.slot_kills B hr hv hv' he hy ha) hz'
  have hne: f (cls p z) ≠ 0:=by
    intro e
    obtain ⟨a,ha⟩:=direction_witness hy'
    apply ha
    rw [hf a,e,mul_zero]
  refine ⟨f (cls p z) / (residueLog hz v y).toAdd,div_ne_zero hne hn,fun x hx a => ?_⟩
  rw [B.slot_ratio (A.tame ho) hx hy hn,LinearMap.smul_apply,smul_eq_mul,hf a]
  ring

end TameUnits.Frame

/- # Simultaneous multiplicative approximation at finite places -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Function
variable {K: Type} [Field K] [NumberField K] {S: Set (PrimeOf K)} [Finite S]

theorem approximate_integers (t: S → Kˣ) (n: S → ℕ)
    (ht: ∀ v,∃ a: 𝓞 K,algebraMap (𝓞 K) K a = (t v: K)) :
    ∃ y: Kˣ,∀ v: S,y / t v ∈ oneNear v.val (n v):=by
  classical
  cases isEmpty_or_nonempty S with
  | inl e => exact ⟨1,fun v => isEmptyElim v⟩
  | inr ne =>
    choose a ha using ht
    let m (v: S):=multiplicity v.val.asIdeal (Ideal.span {a v})
    let I (v: S):=v.val.asIdeal ^ (n v + m v + 1)
    have hi: Pairwise (IsCoprime on I):=
      fun v w h => HeightOneSpectrum.isCoprime_pow_of_ne v.val w.val (fun he => h (Subtype.ext he)) _ _
    obtain ⟨r,hr⟩:=Ideal.exists_forall_sub_mem_ideal hi a
    let z:=algebraMap (𝓞 K) K r
    have h (v: S): v.val.valuation K (z/(t v: K)-1) < radius (n v):=by
      have hn: a v ≠ 0:=by
        intro h
        apply (t v).ne_zero
        rw [← ha,h,map_zero]
      have hv: v.val.valuation K (t v: K) = radius (m v):=by
        rw [← ha,v.val.valuation_of_algebraMap]
        exact v.val.intValuation_eq_exp_neg_multiplicity hn
      rw [← div_self (t v).ne_zero,← sub_div,map_div₀,hv,div_lt_iff₀ (by simp [radius]),
        ← radius_add,lt_radius]
      unfold z
      rw [← ha,← map_sub,v.val.valuation_of_algebraMap]
      exact (v.val.intValuation_le_pow_iff_mem _ _).mpr (hr v)
    have hz: z ≠ 0:=by
      intro h0
      obtain ⟨v⟩:=ne
      have he:=val_near v.val (n v) (h v)
      simp [h0] at he
    exact ⟨Units.mk0 z hz,fun v => (oneNear_iff _ _ _).mpr (by
      rw [Units.val_div_eq_div_val]; exact h v)⟩

omit [Finite S] in
theorem unit_fraction (x: Kˣ) :
    ∃ a b: Kˣ,a/b = x ∧ (∃ u: 𝓞 K,algebraMap (𝓞 K) K u = (a: K)) ∧
      ∃ u: 𝓞 K,algebraMap (𝓞 K) K u = (b: K):=by
  obtain ⟨a,b,_,he⟩:=IsFractionRing.div_surjective (𝓞 K) (x: K)
  have ha: algebraMap (𝓞 K) K a ≠ 0:=by
    intro h
    apply x.ne_zero
    rw [← he,h,zero_div]
  have hb: algebraMap (𝓞 K) K b ≠ 0:=by
    intro h
    apply x.ne_zero
    rw [← he,h,div_zero]
  exact ⟨Units.mk0 _ ha,Units.mk0 _ hb,Units.ext (by rw [Units.val_div_eq_div_val]; exact he),
    ⟨a,rfl⟩,b,rfl⟩

theorem approximate (t: S → Kˣ) (n: S → ℕ) :
    ∃ y: Kˣ,∀ v: S,y / t v ∈ oneNear v.val (n v):=by
  choose a b he ha hb using fun v => unit_fraction (t v)
  obtain ⟨x,hx⟩:=approximate_integers a n ha
  obtain ⟨y,hy⟩:=approximate_integers b n hb
  refine ⟨x/y,fun v => ?_⟩
  rw [← he,div_div_div_comm]
  exact Subgroup.div_mem _ (hx v) (hy v)

end TameUnits

/- # Prescribing norm classes at split primes and the trivial class at other primes -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {p: ℕ} [NeZero p] {v: PrimeOf K} {w: PrimeOf L}

noncomputable abbrev deep (v: PrimeOf K) (p: ℕ):=oneNear v (depth v p + depth v p)

theorem deep_iff (x: Kˣ) :
    x ∈ deep v p ↔ v.valuation K ((x: K)-1) < v.valuation K (p: K)^2:=by
  rw [deep,oneNear_iff,radius_add,← val_depth,sq]

omit [NeZero p] in
theorem deep_local {x: Kˣ} (h: x ∈ deep v p): x ∈ localPowers v p:=
  (le_sup_right: deep v p ≤ localPowers v p) h

theorem deep_below (hw: below K w = v) {x: Kˣ} (h: up K L x ∈ deep w p) :
    x ∈ deep v p:=by
  rw [deep_iff] at h ⊢
  change w.valuation L (algebraMap K L (x: K)-1) < _ at h
  rw [← map_one (algebraMap K L),← map_sub,← map_natCast (algebraMap K L),val_over hw,
    val_over hw,pow_right_comm] at h
  exact lt_of_not_ge fun he => h.not_ge (pow_le_pow_left₀ zero_le he _)

omit [NumberField K] in
theorem deep_conjugate (g: Gal(L/K)) {w' : PrimeOf L} (hw: g • w.asIdeal = w'.asIdeal)
    {x: Lˣ} (h: x ∈ deep w p): onUnits g x ∈ deep w' p:=by
  rw [deep_iff] at h ⊢
  change w'.valuation L (g (x: L)-1) < _
  rw [← map_one g,← map_sub,← map_natCast g,val_galois g hw,val_galois g hw]
  exact h

variable [IsGalois K L]

theorem no_stabilizer (hw: below K w = v) (hv: v ∈ SunRelativeDensity.splitPrimes K L)
    {g: Gal(L/K)} (hg: g • w.asIdeal = w.asIdeal): g = 1:=by
  have h: g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal:=hg
  have hb:=Subgroup.eq_bot_of_card_eq _ (show Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) = 1 by
    rw [stabilizer_card hw,hv.1,hv.2,one_mul])
  rw [hb] at h
  exact h

theorem norm_approx (U: Set (PrimeOf K)) [Finite U] (t: PrimeOf K → Kˣ)
    (hs: ∀ v ∈ U,t v ≠ 1 → v ∈ SunRelativeDensity.splitPrimes K L) :
    ∃ y: Lˣ,∀ v ∈ U,normUnits K y/t v ∈ localPowers v p:=by
  classical
  choose w hw using fun v: PrimeOf K => exists_over L v
  let e (r: PrimeOf L):=if r = w (below K r) then up K L (t (below K r)) else 1
  let: Finite (aboveSet L U):=above_finite L U
  obtain ⟨y,hy⟩:=approximate (fun i: aboveSet L U => e i.val)
    (fun i => depth i.val p + depth i.val p)
  refine ⟨y,fun v hv => deep_local (deep_below (hw v) ?_)⟩
  rw [map_div,norm_up]
  let b (g: Gal(L/K)):=if g = 1 then up K L (t v) else 1
  have hb: ∏ g: Gal(L/K),b g = up K L (t v):=by simp [b]
  rw [← hb,← Finset.prod_div_distrib]
  apply Subgroup.prod_mem
  intro g _
  obtain ⟨r,hr,he⟩:=shift_over g (w v)
  rw [hw] at hr
  have hm: y / e r ∈ deep r p:=hy ⟨r,show below K r ∈ U from hr ▸ hv⟩
  have he' : onUnits g (e r) = b g:=by
    unfold e b
    rw [hr]
    by_cases hg: g = 1
    · subst g
      rw [one_smul] at he
      rw [if_pos (HeightOneSpectrum.ext he),if_pos rfl]
      rfl
    rw [if_neg hg]
    by_cases htr: t v = 1
    · simp [htr]
    rw [if_neg (show r ≠ w v from fun e => hg (no_stabilizer (hw v) (hs v hv htr)
      (by subst r; exact he))),map_one]
  have hn:=deep_conjugate g he hm
  rwa [map_div,he'] at hn

end TameUnits

/- # Vanishing of the prime sum on norms from a radical extension -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank Polynomial
open scoped Pointwise
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {p: ℕ} [hp: Fact p.Prime] {ζ: K}
    {v: PrimeOf K} (hz: IsPrimitiveRoot ζ p) {x: Kˣ} {y: L}
    (hy: y^p = algebraMap K L (x: K))

include hy in
theorem split_local (hx: ord v x = 0) (ht: v.valuation K (p: K) = 1)
    (hd: v.asIdeal.inertiaDegIn (𝓞 L) = 1): x ∈ localPowers v p:=by
  obtain ⟨w,hw⟩:=exists_over L v
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ hw
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(L/K)] at hd
  have hu: w.valuation L y = 1:=pow_val_one _ (p:=p) (by
    rw [hy,val_over hw,(ord_zero_iff _ _).mp hx,one_pow])
  obtain ⟨b,hb,hb'⟩:=approx_base hw hd hu
  have h' : w.valuation L (algebraMap K L (b: K)) = 1:=by rw [val_over hw,hb',one_pow]
  have hc:=residue_prod (w:=w) (fun _: ℕ => y) (fun _ => algebraMap K L (b: K))
    (Finset.range p) (fun _ => hu) (fun _ => h') (fun _ => hb)
  rw [Finset.prod_const,Finset.prod_const,Finset.card_range,hy,← map_pow,← map_sub,val_over hw] at hc
  exact residue_local ht hb' ((pow_lt_pow_iff_left₀ zero_le zero_le
    (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne').mp (hc.trans_eq (one_pow _).symm))

theorem inert_norm (he: Module.finrank K L = p)
    (hr: v.asIdeal.ramificationIdxIn (𝓞 L) = 1)
    (hd: v.asIdeal.inertiaDegIn (𝓞 L) ≠ 1) (z: Lˣ): (p: ℤ) ∣ ord v (normUnits K z):=by
  obtain ⟨w,hw⟩:=exists_over L v
  have hn: Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) ≠ 1:=by
    rw [stabilizer_card hw,hr,one_mul]; exact hd
  have ht:=prime_group he _ hn
  have hv (g: Gal(L/K)): ord w (onUnits g z) = ord w z:=
    ord_over g (show g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal by rw [ht]; trivial) z
  have hc:=ord_up w (normUnits K z)
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ hw
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/K)] at hr
  rw [norm_up,ord_prod,hw,hr,Nat.cast_one,one_mul] at hc
  simp only [hv,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,he,Int.nsmul_eq_mul] at hc
  exact ⟨_,hc.symm⟩

include hy hz in
theorem norm_pair (he: Module.finrank K L = p) (hn: x ∉ (power Kˣ p).range)
    (hx: ord v x = 0) (ht: v.valuation K (p: K) = 1)
    (z: Lˣ) (c: ZMod p) :
    (ord v (normUnits K z): ZMod p) * (c * (residueLog hz v x).toAdd) = 0:=by
  by_cases hd: v.asIdeal.inertiaDegIn (𝓞 L) = 1
  · rw [(log_iff hz ht hx).mpr (split_local hy hx ht hd),toAdd_one,mul_zero,mul_zero]
  have hr:=unit_unramified hz hy he (not_scalar hn hy) ((ord_zero_iff _ _).mp hx) ht
  have hc:=inert_norm he hr hd z
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  rw [hc,zero_mul]

end TameUnits

/- # A locality property of the power pairing -/

namespace TameUnits.Frame
open NumberField IsDedekindDomain RamificationRank Polynomial
variable {K: Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}
    {U: Set (PrimeOf K)} [Finite U] (B: Frame hz U)

theorem locality (D: Profiles U p) (a: U.unit K)
    (h: ∀ v: U,D v = 1 ∨ a.val ∈ localPowers v.val p) :
    B.symbol D (cls p a) = 0:=by
  classical
  by_cases ha: a.val ∈ (power Kˣ p).range
  · obtain ⟨z,hz'⟩:=ha
    have hm: z^p ∈ U.unit K:=(show z^p = a.val from hz') ▸ a.property
    have he: cls p a = 0:=(cls_eq_zero _ _).mpr ⟨⟨z,mem_of_pow_mem U hm⟩,Subtype.ext hz'⟩
    rw [he,map_zero]
  let f:=X^p - C (a.val: K)
  let L:=f.SplittingField
  have ht: (primitiveRoots p K).Nonempty:=⟨ζ,(mem_primitiveRoots hp.out.pos).mpr hz⟩
  have hf:=X_pow_sub_C_irreducible_of_prime hp.out (not_pow ha)
  let: IsGalois K L:=isGalois_of_isSplittingField_X_pow_sub_C ht hf L
  let: NumberField L:=NumberField.of_module_finite K L
  have he:=finrank_of_isSplittingField_X_pow_sub_C ht hf L
  have hy:=rootOfSplitsXPowSubC_pow (n:=p) (a.val: K) L
  obtain ⟨x,hx⟩:=B.represent D
  let t (v: PrimeOf K):=if a.val ∈ localPowers v p then x else 1
  have hs (v) (_: v ∈ U) (hv: t v ≠ 1): v ∈ SunRelativeDensity.splitPrimes K L:=by
    have hloc: a.val ∈ localPowers v p:=by by_contra hn; exact hv (if_neg hn)
    exact local_split hz ha hy he hloc
  obtain ⟨y,hy'⟩:=norm_approx (p:=p) U t hs
  have hd: profile U p (normUnits K y) = D:=by
    funext v
    have hh: ((normUnits K y): LocalClass v.val p) = (t v.val: LocalClass v.val p):=
      QuotientGroup.eq_iff_div_mem.mpr (hy' _ v.property)
    refine hh.trans ?_
    unfold t
    split
    · exact congrFun hx v
    · exact ((h v).resolve_right (by assumption)).symm
  let z:=normUnits K y
  have hfin: ({v | ord v z ≠ 0} \ U).Finite:=(ord_support z).sdiff
  rw [← hd]
  change B.value z a = _
  rw [B.prime_sum z a (B:=hfin.toFinset) (fun _ hv => (hfin.mem_toFinset.mp hv).2)
    (fun _ hv hne => hfin.mem_toFinset.mpr ⟨hne,hv⟩)]
  refine Finset.sum_eq_zero fun v hv => ?_
  have ho:=(hfin.mem_toFinset.mp hv).2
  exact norm_pair hz hy he ha (ord_criterion.mp a.property v ho) (B.tame ho) y _

theorem only_slot {v: PrimeOf K} (x: Kˣ) (a: U.unit K)
    (h: ∀ w ∈ U,w ≠ v → a.val ∈ localPowers w p) :
    B.value x a = B.symbol (slot U p v x) (cls p a):=by
  have hd: B.symbol (profile U p x / slot U p v x) (cls p a) = 0:=by
    apply B.locality
    intro w
    by_cases hw: w.val = v
    · left
      obtain ⟨w,h'⟩:=w
      change w = v at hw
      subst w
      change (x: LocalClass v p) / slot U p v x ⟨v,h'⟩ = 1
      rw [slot_at,div_eq_one]
    exact Or.inr (h _ w.property hw)
  rw [symbol,QuotientGroup.mk_div,ofMul_div,map_sub,LinearMap.sub_apply,sub_eq_zero] at hd
  exact hd

end TameUnits.Frame

/- # Weighted reciprocity with unrestricted behavior at the original set of primes -/

namespace TameUnits.Frame
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}
    {S U: Set (PrimeOf K)} [Finite S] [Finite U]
    (A: Frame hz S) (B: Frame hz U) (h: S ⊆ U)
    {v: PrimeOf K} (hv: v ∈ U) (ho: v ∉ S)

include A h hv ho in
theorem reciprocity :
    ∃ d: ZMod p,d ≠ 0 ∧ ∀ (a: U.unit K),(∀ w ∈ U,w ≠ v → a.val ∈ localPowers w p) →
      ∀ x: Kˣ,ord v x = 0 → ∀ C: Finset (PrimeOf K),
        (∀ w ∈ C,w ∉ U) → (∀ w ∉ U,ord w x ≠ 0 → w ∈ C) →
        d * (residueLog hz v x).toAdd * (ord v a.val: ZMod p) =
          ∑ w ∈ C,(ord w x: ZMod p) * (B.weight w * (residueLog hz w a.val).toAdd):=by
  obtain ⟨d,hd,he⟩:=A.slot_rule B h hv ho
  refine ⟨d,hd,fun a ha x hx C hc hc' => ?_⟩
  rw [← he x hx a,← B.only_slot x a ha,← B.prime_sum x a hc hc']

omit [Finite S] in
theorem single_sum {x: Kˣ} (a: U.unit K) (hv: v ∉ U) (hx: ∀ w ∉ U,w ≠ v → ord w x = 0) :
    B.value x a = (ord v x: ZMod p) * (B.weight v * (residueLog hz v a.val).toAdd):=by
  classical
  rw [B.prime_sum x a (B:={v}) (by simpa using hv) (fun w hw hn =>
    Finset.mem_singleton.mpr (by by_contra h; exact hn (hx w hw h))),Finset.sum_singleton]

include h in
theorem weight_change :
    ∃ c: ZMod p,c ≠ 0 ∧ ∀ v ∉ U,direction hz S v ≠ 0 → A.weight v = c * B.weight v:=by
  obtain ⟨c,hc,he⟩:=A.compatible B h
  refine ⟨c,hc,fun v hv hn => ?_⟩
  obtain ⟨a,ha⟩:=direction_witness hn
  have hv' : v ∉ S:=mt (@h _) hv
  obtain ⟨hg,hg'⟩:=gen_change (p:=p) A.hs h hv
  have hu:=he _ hg a
  have h' : B.value (generatorAt S v) (enlarge h a) = B.value (generatorAt U v) (enlarge h a):=by
    rw [value_def,hg']; rfl
  rw [A.weighted hv',h',B.weighted hv,← mul_assoc] at hu
  exact mul_right_cancel₀ ha hu

end TameUnits.Frame

/- # Residues fixed by a non-inertial involution -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise

theorem square_kernel {G H: Type} [CommGroup G] [CommGroup H] [Finite H]
    (f: G →* H) (χ: G →* Target 2)
    (h: ∀ x,χ x = 1 → ∃ y,(f y)^2 = f x)
    {b: G} (hb: f b ≠ 1) (hs: (f b)^2 = 1) {a: G} (ha: f a = 1): χ a = 1:=by
  by_contra hn
  have ht: ∀ c d: Target 2,c ≠ 1 → d ≠ 1 → d = c:=by
    change ∀ c d: ZMod 2,c ≠ 0 → d ≠ 0 → d = c
    decide
  have hf: Function.Surjective (fun x: f.range => x^2):=by
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy⟩: ∃ y,(f y)^2 = f x:=by
      by_cases hx: χ x = 1
      · exact h x hx
      obtain ⟨y,hy⟩:=h (x/a) (by rw [map_div,div_eq_one]; exact ht _ _ hn hx)
      rw [map_div,ha,div_one] at hy
      exact ⟨y,hy⟩
    exact ⟨⟨_,y,rfl⟩,Subtype.ext hy⟩
  have hin:=(Finite.injective_iff_surjective).mpr hf
  have he: (⟨_,b,rfl⟩: f.range) ^ 2 = (1: f.range)^2:=Subtype.ext (by
    rw [one_pow]; exact hs)
  exact hb (congrArg Subtype.val (hin he))

variable {K: Type} [Field K] [NumberField K] {v: PrimeOf K} {σ: Gal(K/ℚ)}
    (h: σ • v.asIdeal = v.asIdeal)

noncomputable def atConj (h: σ • v.asIdeal = v.asIdeal): atUnit v →* atUnit v:=
  ((onUnits σ).comp (atUnit v).subtype).codRestrict _ (fun x =>
    (atUnit_iff _ _).mpr ((val_galois σ h _).trans ((atUnit_iff _ _).mp x.property)))

theorem diff_multiply {G: Type} [CommGroup G] (x y z t: G) :
    x*y/(z*t) = (x/z)*(y/t):=by rw [mul_div_mul_comm]

noncomputable def residueDiff (h: σ • v.asIdeal = v.asIdeal): atUnit v →* shortQuot v 0:=
  let q:=QuotientGroup.mk' ((oneNear v 0).subgroupOf (atUnit v))
  { toFun x:=q (atConj h x) / q x
    map_one' :=by rw [map_one,map_one,div_eq_one]
    map_mul' x y:=by rw [map_mul,map_mul,map_mul]; exact diff_multiply (G:=shortQuot v 0) (q (atConj h x)) (q (atConj h y)) (q x) (q y) }

theorem diff_iff (x: atUnit v) :
    residueDiff h x = 1 ↔ v.valuation K (σ (x.val: K)-(x.val: K)) < 1:=by
  change (↑(atConj h x): shortQuot v 0) / (x: shortQuot v 0) = 1 ↔ _
  rw [div_eq_one,short_eq,show radius 0 = 1 by simp [radius]]
  change v.valuation K (σ (x.val: K)-(x.val: K)) < 1 ↔ _
  rfl

theorem diff_congr {x y: atUnit v} (he: (x: shortQuot v 0) = y) :
    residueDiff h x = residueDiff h y:=by
  have he' : (↑(atConj h x): shortQuot v 0) = atConj h y:=by
    rw [short_eq] at he ⊢
    change v.valuation K (σ (x.val: K) - σ (y.val: K)) < _
    rw [← map_sub,val_galois σ h]
    exact he
  change (↑(atConj h x): shortQuot v 0) / (x: shortQuot v 0) =
    (↑(atConj h y): shortQuot v 0) / (y: shortQuot v 0)
  rw [he,he']

end TameUnits

/- # The residue square test at an unramified fixed prime -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
open scoped Pointwise
variable {K: Type} [Field K] [NumberField K] {v: PrimeOf K} {σ: Gal(K/ℚ)}
    (h: σ • v.asIdeal = v.asIdeal) (hσ: σ^2 = 1)
    (hu: σ ∉ v.asIdeal.inertia Gal(K/ℚ))

theorem involute (hσ: σ^2 = 1) (x: K): σ (σ x) = x:=by
  rw [sq] at hσ
  exact DFunLike.congr_fun hσ x

include hσ hu in
theorem anti_unit: ∃ b: atUnit v,σ (b.val: K) = -(b.val: K):=by
  obtain ⟨a,ha⟩: ∃ a: 𝓞 K,σ • a - a ∉ v.asIdeal:=by
    by_contra! ht
    exact hu ht
  let x:=algebraMap (𝓞 K) K a
  have he: algebraMap (𝓞 K) K (σ • a-a) = σ x-x:=rfl
  have hm:=v.valuation_le_one (K:=K) (σ • a - a)
  have hv: v.valuation K (σ x-x) = 1:=by
    rw [← he]
    exact le_antisymm hm (le_of_not_gt fun h => ha ((v.valuation_lt_one_iff_mem _).mp h))
  have hn: σ x-x ≠ 0:=by intro e; simp [e] at hv
  refine ⟨⟨Units.mk0 _ hn,(atUnit_iff _ _).mpr hv⟩,?_⟩
  change σ (σ x-x) = -(σ x-x)
  rw [map_sub,involute hσ,neg_sub]

include hσ hu h in
theorem fixed_residue {ζ: K} (hz: IsPrimitiveRoot ζ 2) (ht: v.valuation K (2: K) = 1)
    {x: Kˣ} (hx: ord v x = 0) (hfx: v.valuation K (σ (x: K)-(x: K)) < 1) :
    residueLog hz v x = 1:=by
  let: Finite (shortQuot v 0):=short_finite _ _
  have ht' : v.valuation K ((2: ℕ): K) = 1:=by simpa using ht
  obtain ⟨b,hb⟩:=anti_unit hσ hu
  have hb' : v.valuation K (b.val: K) = 1:=(atUnit_iff _ _).mp b.property
  have hn: residueDiff h b ≠ 1:=by
    intro e
    have h' :=(diff_iff h b).mp e
    rw [hb,show -(b.val: K)-b.val = -(2*(b.val: K)) by ring,
      Valuation.map_neg,map_mul,ht,hb',one_mul] at h'
    exact lt_irrefl _ h'
  have hs: (residueDiff h b)^2 = 1:=by
    rw [← map_pow,diff_iff]
    change v.valuation K ((σ (↑(b.val^2): K))-(↑(b.val^2): K)) < 1
    rw [Units.val_pow_eq_pow_val,map_pow,hb,neg_sq,sub_self,map_zero]
    exact zero_lt_one
  let χ:=(residueLog hz v).comp (atUnit v).subtype
  let a: atUnit v:=⟨x,(atUnit_iff _ _).mpr ((ord_zero_iff _ _).mp hx)⟩
  change χ a = 1
  refine square_kernel (G:=↥(atUnit v)) (H:=shortQuot v 0) (residueDiff h) χ ?_ (b:=b) hn hs (a:=a) ((diff_iff h a).mpr hfx)
  intro t ht
  have hloc:=(log_iff hz ht' ((ord_zero_iff _ _).mpr ((atUnit_iff _ _).mp t.property))).mp ht
  obtain ⟨z,hz'⟩:=(short_iff ht' t).mpr hloc
  obtain ⟨y,rfl⟩:=QuotientGroup.mk_surjective z
  refine ⟨y,?_⟩
  rw [← map_pow]
  apply diff_congr
  rw [QuotientGroup.mk_pow]
  exact hz'

end TameUnits

/- # Action of the Galois group on the primes and power classes -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K: Type} [Field K] [NumberField K] [IsGalois ℚ K]

noncomputable def translate (σ: Gal(K/ℚ)) (v: PrimeOf K):=(shift_over σ⁻¹ v).choose

theorem translate_ideal (σ: Gal(K/ℚ)) (v: PrimeOf K) :
    σ • v.asIdeal = (translate σ v).asIdeal:=by
  have h:=(shift_over σ⁻¹ v).choose_spec.2
  exact (congrArg (fun J => σ • J) h.symm).trans (smul_inv_smul _ _)

theorem translate_mul (σ τ: Gal(K/ℚ)) (v: PrimeOf K) :
    translate (σ*τ) v = translate σ (translate τ v):=by
  apply HeightOneSpectrum.ext
  rw [← translate_ideal,← translate_ideal,← translate_ideal,mul_smul]

@[simp] theorem translate_one (v: PrimeOf K): translate 1 v = v:=by
  apply HeightOneSpectrum.ext
  rw [← translate_ideal,one_smul]

@[simp] theorem translate_inv (σ: Gal(K/ℚ)) (v: PrimeOf K) :
    translate σ⁻¹ (translate σ v) = v:=by rw [← translate_mul,inv_mul_cancel,translate_one]

theorem translate_injective (σ: Gal(K/ℚ)): Function.Injective (translate σ):=
  Function.LeftInverse.injective (translate_inv σ)

theorem ord_translate (σ: Gal(K/ℚ)) (v: PrimeOf K) (x: Kˣ) :
    ord (translate σ v) (onUnits σ x) = ord v x:=
  ord_over σ (translate_ideal _ _) x

@[simp] theorem units_inv (σ: Gal(K/ℚ)) (x: Kˣ) :
    onUnits σ⁻¹ (onUnits σ x) = x:=by
  apply Units.ext
  exact σ.symm_apply_apply _

theorem units_mul (σ τ: Gal(K/ℚ)) (x: Kˣ) :
    onUnits (σ*τ) x = onUnits σ (onUnits τ x):=rfl

variable {p: ℕ} [NeZero p] {v: PrimeOf K} {x: Kˣ}

theorem local_translate (σ: Gal(K/ℚ)) (hx: x ∈ localPowers v p) :
    onUnits σ x ∈ localPowers (translate σ v) p:=by
  obtain ⟨y,hy⟩:=(local_iff _ _ _).mp hx
  refine (local_iff _ _ _).mpr ⟨onUnits σ y,?_⟩
  rw [← map_pow,← map_div,← deep_iff]
  exact deep_conjugate σ (translate_ideal _ _) ((deep_iff _).mpr hy)

theorem local_translate_iff (σ: Gal(K/ℚ)) :
    onUnits σ x ∈ localPowers (translate σ v) p ↔ x ∈ localPowers v p:=by
  refine ⟨fun h => ?_,local_translate _⟩
  simpa using local_translate σ⁻¹ h

omit [NeZero p] in
theorem tame_translate (σ: Gal(K/ℚ)) (ht: v.valuation K (p: K) = 1) :
    (translate σ v).valuation K (p: K) = 1:=by
  rw [← map_natCast σ,val_galois σ (translate_ideal _ _),ht]

omit [IsGalois ℚ K] in
theorem valuation_order (v: PrimeOf K) (x: Kˣ) :
    v.valuation K (x: K) = WithZero.exp (-ord v x):=by
  rw [ord,neg_neg,← v.valuationOfNeZero_eq]
  rfl

omit [IsGalois ℚ K] in
theorem ord_pos_iff (v: PrimeOf K) (x: Kˣ) :
    0 < ord v x ↔ v.valuation K (x: K) < 1:=by
  rw [valuation_order,← WithZero.exp_zero (M:=ℤ),WithZero.exp_lt_exp,neg_lt_zero]

omit [IsGalois ℚ K] in
theorem ord_ge_iff (v: PrimeOf K) (x: Kˣ) :
    0 ≤ ord v x ↔ v.valuation K (x: K) ≤ 1:=by
  rw [valuation_order,← WithZero.exp_zero (M:=ℤ),WithZero.exp_le_exp,neg_nonpos]

end TameUnits

/- # Comparing conjugate quadratic characters -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] {p: ℕ} [hp: Fact p.Prime]
    {v: PrimeOf K} {ζ: K} (hz: IsPrimitiveRoot ζ p) {x y: Kˣ}

theorem log_congr (ht: v.valuation K (p: K) = 1)
    (hy: ord v y = 0) (h: v.valuation K ((x: K)-y) < 1) :
    ord v x = 0 ∧ residueLog hz v x = residueLog hz v y:=by
  have hv:=(ord_zero_iff v _).mp hy
  have hx:=(ord_zero_iff v x).mpr (((v.valuation K).map_eq_of_sub_lt
    (show v.valuation K ((x: K)-y) < v.valuation K (y: K) by rw [hv]; exact h)).trans hv)
  refine ⟨hx,?_⟩
  rw [← div_eq_one,← map_div]
  apply (log_iff hz ht (by rw [ord_div,hx,hy,sub_zero])).mpr
  apply (local_iff _ _ _).mpr
  refine ⟨1,?_⟩
  rw [one_pow,div_one,val_div_one v x y hv,ht,one_pow]
  exact h

theorem two_nonzero: ∀ a: ZMod 2,a ≠ 0 → a = 1:=by decide

theorem two_add: ∀ a: ZMod 2,a + a = 0:=by decide

variable [IsGalois ℚ K] (σ: Gal(K/ℚ)) {η: K} (hη: IsPrimitiveRoot η 2)

theorem log_conjugate (ht: v.valuation K ((2: ℕ): K) = 1) (hx: ord v x = 0) :
    residueLog hη (translate σ v) (onUnits σ x) = residueLog hη v x:=by
  have he: residueLog hη (translate σ v) (onUnits σ x) = 1 ↔ residueLog hη v x = 1:=by
    rw [log_iff hη (tame_translate σ ht) ((ord_translate σ _ _).trans hx),log_iff hη ht hx,
      local_translate_iff]
  by_cases h: residueLog hη v x = 1
  · exact (he.mpr h).trans h.symm
  exact Multiplicative.toAdd.injective
    ((two_nonzero _ (mt he.mp h)).trans (two_nonzero _ h).symm)

theorem anti_order (h: σ (x: K) = -(x: K)) (v: PrimeOf K) :
    ord (translate σ v) x = ord v x:=by
  have hv:=val_galois σ (translate_ideal σ v) (x: K)
  rw [h,Valuation.map_neg,valuation_order,valuation_order,WithZero.exp_inj,neg_inj] at hv
  exact hv

theorem anti_log (ht: v.valuation K ((2: ℕ): K) = 1)
    (hσ: σ^2 = 1) (hx: ord v x = 0)
    (hm: v.valuation K (σ (x: K) - (x: K)) < 1) :
    residueLog hη (translate σ v) x = residueLog hη v x:=by
  obtain ⟨hz',he⟩:=log_congr hη (x:=onUnits σ x) ht hx hm
  have hc:=log_conjugate σ hη ht hz'
  have hi: onUnits σ (onUnits σ x) = x:=Units.ext (involute hσ _)
  rw [hi] at hc
  exact hc.trans he

end TameUnits

/- # Cancellation of the primes dividing an anti-invariant difference -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K: Type} [Field K] [NumberField K] [IsGalois ℚ K]

def Stable (S: Set (PrimeOf K)): Prop:=
  ∀ σ: Gal(K/ℚ),∀ v ∈ S,translate σ v ∈ S

def NoInertia (S: Set (PrimeOf K)): Prop:=
  ∀ v ∉ S,∀ σ: Gal(K/ℚ),σ ∈ v.asIdeal.inertia Gal(K/ℚ) → σ = 1

variable {S: Set (PrimeOf K)} {σ: Gal(K/ℚ)} {v: PrimeOf K} {x b: Kˣ}
    (hs: Stable S) (hu: NoInertia S)

theorem Stable.out (hs: Stable S) (σ: Gal(K/ℚ)) (hv: v ∉ S): translate σ v ∉ S:=by
  intro h
  exact hv ((translate_inv σ v) ▸ hs σ⁻¹ _ h)

theorem diff_info (hb: (b: K) = σ (x: K)-(x: K))
    (hx: ord v x = 1) (hσ: ord v (onUnits σ x) = 0)
    {p: ℕ} [Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p) (ht: v.valuation K (p: K) = 1) :
    ord v b = 0 ∧ residueLog hz v b = residueLog hz v (onUnits σ x):=by
  refine log_congr hz ht hσ ?_
  change v.valuation K ((b: K)-σ (x: K)) < 1
  rw [hb,sub_right_comm,sub_self,zero_sub,Valuation.map_neg]
  exact (ord_pos_iff _ _).mp (hx.symm ▸ zero_lt_one)

theorem anti_of_diff (hσ: σ^2 = 1) (hb: (b: K) = σ (x: K)-(x: K)) :
    σ (b: K) = -(b: K):=by
  rw [hb,map_sub,involute hσ,neg_sub]

namespace Frame
variable {ζ: K} {hz: IsPrimitiveRoot ζ 2} (A: Frame hz S)
    (hσ: σ^2 = 1) (hne: σ ≠ 1)
    (hb: (b: K) = σ (x: K)-(x: K))
    (h₀: ∀ w ∉ S,0 ≤ ord w x)
    (h₁: ∀ w ∉ S,ord w b ≠ 0 → ord w x = 0)

include hs hσ hb h₀ in
theorem difference_small {w: PrimeOf K} (hw: w ∉ S) (hw' : ord w b ≠ 0) :
    w.valuation K (σ (x: K)-(x: K)) < 1:=by
  have he: translate σ (translate σ w) = w:=by rw [← translate_mul,← sq,hσ,translate_one]
  have hy:=(ord_ge_iff _ _).mp (h₀ _ (hs.out σ hw))
  have hx:=(ord_ge_iff _ _).mp (h₀ _ hw)
  have ha:=val_galois σ (translate_ideal σ (translate σ w)) (x: K)
  rw [he] at ha
  exact lt_of_le_of_ne ((w.valuation K).map_sub_le (ha.trans_le hy) hx)
    (fun e => hw' ((ord_zero_iff _ _).mpr (hb ▸ e)))

include A hs hu hσ hne hb h₀ h₁ in
theorem diff_sum (C: Finset (PrimeOf K)) (hc: ∀ w,w ∈ C ↔ w ∉ S ∧ ord w b ≠ 0) :
    ∑ w ∈ C,(ord w b: ZMod 2) * (residueLog hz w x).toAdd = 0:=by
  have hanti:=anti_of_diff hσ hb
  have hsmall (w) (hw: w ∈ C):=difference_small hs hσ hb h₀ ((hc w).mp hw).1 ((hc w).mp hw).2
  have hc' (w) (hw: w ∈ C):=h₁ _ ((hc w).mp hw).1 ((hc w).mp hw).2
  refine Finset.sum_involution (fun w _ => translate σ w) ?_ ?_ ?_ ?_
  · intro w hw
    have ht:=A.tame ((hc w).mp hw).1
    rw [anti_order σ hanti,anti_log σ hz ht hσ (hc' w hw) (hsmall w hw),two_add]
  · intro w hw hn he
    have hfix: σ • w.asIdeal = w.asIdeal:=by rw [translate_ideal,he]
    have hout:=((hc w).mp hw).1
    have hu' : σ ∉ w.asIdeal.inertia Gal(K/ℚ):=fun h => hne (hu _ hout _ h)
    have ht: w.valuation K (2: K) = 1:=by simpa using A.tame hout
    exact hn (by rw [fixed_residue hfix hσ hu' hz ht (hc' w hw) (hsmall w hw),toAdd_one,mul_zero])
  · intro w hw
    obtain ⟨hw,ho⟩:=(hc w).mp hw
    exact (hc _).mpr ⟨hs.out σ hw,by rw [anti_order σ hanti]; exact ho⟩
  · intro w _
    rw [← translate_mul,← sq,hσ,translate_one]

end Frame
end TameUnits

/- # Vanishing of the quadratic self-interaction for an involution -/

namespace TameUnits.Frame
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {S: Set (PrimeOf K)} [Finite S] {σ: Gal(K/ℚ)} {v: PrimeOf K} {x: Kˣ}
    {ζ: K} {hz: IsPrimitiveRoot ζ 2} (A: Frame hz S)

include A in
theorem involution (hs: Stable S) (hu: NoInertia S) (hv: v ∉ S)
    (hσ: σ^2 = 1) (hd: translate σ v ≠ v) (hx: ord v x = 1)
    (ho: ∀ w ∉ S,w ≠ v → ord w x = 0) (hl: profile S 2 x = 1) :
    residueLog hz (translate σ v) x = 1:=by
  classical
  have hne: σ ≠ 1:=fun h => hd (by rw [h,translate_one])
  have he: translate σ (translate σ v) = v:=by rw [← translate_mul,← sq,hσ,translate_one]
  have hy:=ord_translate σ (translate σ v) x
  rw [he,ho _ (hs.out σ hv) hd] at hy
  have hd' : σ (x: K)-(x: K) ≠ 0:=by
    intro h
    have h' : onUnits σ x = x:=Units.ext (sub_eq_zero.mp h)
    rw [h',hx] at hy
    contradiction
  let b:=Units.mk0 _ hd'
  have hb: (b: K) = σ (x: K)-(x: K):=rfl
  obtain ⟨hbv,hb'⟩:=diff_info hb hx hy hz (A.tame hv)
  let U:=insert v S
  have h: S ⊆ U:=Set.subset_insert _ _
  have hv' : v ∈ U:=Set.mem_insert _ _
  let: Finite U:=(Set.toFinite S).insert _
  obtain ⟨B⟩:=A.extend h
  have hmem: x ∈ U.unit K:=ord_criterion.mpr fun w hw =>
    ho w (mt (@h _) hw) (by rintro rfl; contradiction)
  have hloc (w) (hw: w ∈ U) (hn: w ≠ v): x ∈ localPowers w 2:=
    (profile_zero _ _ _).mp hl w ((Set.mem_insert_iff.mp hw).resolve_left hn)
  obtain ⟨d,hdd,hr⟩:=A.reciprocity B h hv' hv
  have hfin: ({w | ord w b ≠ 0} \ S).Finite:=(ord_support b).sdiff
  let C:=hfin.toFinset
  have hc (w): w ∈ C ↔ w ∉ S ∧ ord w b ≠ 0:=hfin.mem_toFinset.trans and_comm
  have hC (w) (hw: w ∈ C): w ∉ U:=by
    obtain ⟨hw,hn⟩:=(hc w).mp hw
    exact fun h' => (Set.mem_insert_iff.mp h').elim (fun e => hn (by rw [e,hbv])) hw
  have hC' (w) (hw: w ∉ U) (hn: ord w b ≠ 0):=(hc w).mpr ⟨mt (@h w) hw,hn⟩
  have h₀ (w) (hw: w ∉ S): 0 ≤ ord w x:=by
    by_cases e: w = v
    · rw [e,hx]; exact zero_le_one
    rw [ho _ hw e]
  have h₁ (w) (hw: w ∉ S) (hn: ord w b ≠ 0): ord w x = 0:=
    ho w hw (by rintro rfl; contradiction)
  have ht:=hr ⟨x,hmem⟩ hloc b hbv C hC hC'
  change d * _ * (ord v x: ZMod 2) =
    ∑ w ∈ C,(ord w b: ZMod 2) * (B.weight w * (residueLog hz w x).toAdd) at ht
  simp only [two_nonzero _ hdd,one_mul,hx,Int.cast_one,mul_one,
    show ∀ w,B.weight w = 1 from fun w => two_nonzero _ (B.weight_ne w)] at ht
  rw [diff_sum hs hu A hσ hne hb h₀ h₁ C hc,hb'] at ht
  have hc' :=log_conjugate σ hz (A.tame hv) hy
  have hi: onUnits σ (onUnits σ x) = x:=Units.ext (involute hσ _)
  rw [hi] at hc'
  exact hc'.trans ht

end TameUnits.Frame

/- # Removing multiples of p from divisors at added primes -/

namespace TameUnits
open NumberField IsDedekindDomain RamificationRank
variable {K: Type} [Field K] [NumberField K] {S T U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}

omit hp in
theorem clear_orders (hs: PrincipalOutside S) {x: Kˣ}
    (hx: ∀ v ∈ T,v ∉ S → (p: ℤ) ∣ ord v x) :
    ∃ z: Kˣ,x/z^p ∈ extraUnits S T ∧ ∀ v ∉ T,v ∉ S → ord v (x/z^p) = ord v x:=by
  classical
  let a (v: PrimeOf K):=if v ∈ T then ord v x / p else 0
  have hf: {v | a v ≠ 0}.Finite:=(ord_support x).subset fun v h => by
    change a v ≠ 0 at h
    by_contra hn
    change ¬ord v x ≠ 0 at hn
    simp [a,not_not.mp hn] at h
  obtain ⟨z,hz⟩:=hs.prescribe a hf
  refine ⟨z,fun v hv hv' => ?_,fun v hv hv' => ?_⟩
  · rw [ord_div,ord_pow,hz _ hv',show a v = _ from if_pos hv,Int.mul_ediv_cancel' (hx v hv hv'),
      sub_self]
  · rw [ord_div,ord_pow,hz _ hv',show a v = 0 from if_neg hv,mul_zero,sub_zero]

theorem unit_clear (hs: PrincipalOutside S) (h: S ⊆ T) {x: T.unit K}
    (hx: ∀ v ∈ T,v ∉ S → (p: ℤ) ∣ ord v x.val) :
    ∃ (a: S.unit K) (z: T.unit K),x = enlarge h a * z^p:=by
  obtain ⟨z,he,ho⟩:=clear_orders hs hx
  have hm: x.val/z^p ∈ S.unit K:=by
    apply ord_criterion.mpr
    intro v hv
    by_cases ht: v ∈ T
    · exact he _ ht hv
    rw [ho _ ht hv,ord_criterion.mp x.property _ ht]
  have hz: z ∈ T.unit K:=by
    apply mem_of_pow_mem (p:=p)
    have h' :=(T.unit K).div_mem x.property (Set.unit_mono h hm)
    rwa [div_div_cancel] at h'
  exact ⟨⟨_,hm⟩,⟨z,hz⟩,Subtype.ext (div_mul_cancel x.val (z^p)).symm⟩

omit hp in
theorem profile_div_power (T: Set (PrimeOf K)) (x z: Kˣ) :
    profile T p (x/z^p) = profile T p x:=by rw [map_div,map_pow,profiles_pow,div_one]

namespace Frame
variable [Finite S] [Finite T] (A: Frame hz S) (B: Frame hz T) (h: S ⊆ T)

include A h in
theorem nontrivial [IsTotallyComplex K] {x: Kˣ} (he: profile S p x = 1)
    (hx: ∀ v ∈ T,v ∉ S → (p: ℤ) ∣ ord v x) (hn: profile T p x ≠ 1) :
    B.symbol (profile T p x) ≠ 0:=by
  intro hf
  obtain ⟨u,hu⟩:=zero_profile hf
  have h' : profile T p u.val = profile T p x:=hu
  have hdiv (v) (hv: v ∈ T) (ho: v ∉ S): (p: ℤ) ∣ ord v u.val:=by
    have ht: u.val/x ∈ localPowers v p:=(profile_zero T p _).mp
      (by rw [map_div,div_eq_one]; exact h') _ hv
    have hd:=local_ord ht
    rw [ord_div] at hd
    exact (dvd_sub_left (hx _ hv ho)).mp hd
  obtain ⟨a,z,rfl⟩:=unit_clear A.hs h hdiv
  have hua: profile T p a.val = profile T p x:=by
    change profile T p (a.val*z.val^p) = _ at h'
    rwa [map_mul,map_pow,profiles_pow,mul_one] at h'
  have ha: a ∈ (unitProfile S p).ker:=(profile_restrict h hua).trans he
  rw [unit_kernel hz A.hs A.hw] at ha
  obtain ⟨b,hb⟩:=ha
  have ha' : b.val ^ p = a.val:=congrArg Subtype.val hb
  exact hn (by rw [← hua,← ha',map_pow,profiles_pow])

end Frame
end TameUnits

/- # The compatibility condition for new unramified local data -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K F: Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {T U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}

theorem ord_root {v: PrimeOf K} (hv: v ∉ SunRelativeDensity.ramified K F)
    {x: Kˣ} {y: F} (hy: y^p = algebraMap K F (x: K)): (p: ℤ) ∣ ord v x:=by
  obtain ⟨w,hw⟩:=exists_over F v
  have he:=SunRelativeDensity.unramified K F v hv
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ hw
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(F/K)] at he
  have hn: y ≠ 0:=by
    intro e
    rw [e,zero_pow hp.out.ne_zero] at hy
    exact x.ne_zero ((map_eq_zero_iff (algebraMap K F) (algebraMap K F).injective).mp hy.symm)
  have hh: (Units.mk0 y hn)^p = up K F x:=Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hy)
  have ht:=ord_up w x
  rw [← hh,ord_pow,hw,he,Nat.cast_one,one_mul] at ht
  exact ⟨_,ht.symm⟩

namespace Frame
variable [Finite T] [Finite U] (A: Frame hz T) (B: Frame hz U) (h: T ⊆ U)

include h in
theorem trivial_extension {x: Kˣ} (hx: x ∈ extraUnits T U)
    (hr: ∀ v ∈ U,v ∉ T → v ∉ SunRelativeDensity.ramified K F)
    (hc: TrivialOver F (A.symbol (profile T p x))) :
    TrivialOver F (B.symbol (profile U p x)):=by
  intro a y hy
  have hd (v) (hv: v ∈ U) (ho: v ∉ T): (p: ℤ) ∣ ord v a.val:=ord_root (hr v hv ho) hy
  obtain ⟨b,z,rfl⟩:=unit_clear A.hs h hd
  have he: (y/algebraMap K F (z.val: K))^p = algebraMap K F (b.val: K):=by
    change y^p = algebraMap K F (↑(b.val*z.val^p): K) at hy
    rw [div_pow,hy,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,mul_div_cancel_right₀]
    exact pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap K F).injective).mpr z.val.ne_zero)
  obtain ⟨c,hc',hc''⟩:=A.compatible B h
  have he' :=hc'' _ hx b
  have hb: A.value x b = 0:=hc b _ he
  rw [hb] at he'
  have hp' : cls p (z^p) = 0:=(cls_eq_zero _ _).mpr ⟨z,rfl⟩
  rw [cls_mul,hp',add_zero]
  exact (mul_eq_zero.mp he'.symm).resolve_left hc'

end Frame

theorem degree_one_inertia {v: PrimeOf K} (hv: v.asIdeal.absNorm.Prime)
    {σ: Gal(K/ℚ)} (h: σ • v.asIdeal = v.asIdeal): σ ∈ v.asIdeal.inertia Gal(K/ℚ):=by
  let: Finite (𝓞 K ⧸ v.asIdeal):=Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let: Fintype (𝓞 K ⧸ v.asIdeal):=Fintype.ofFinite _
  let: NeZero v.asIdeal.absNorm:=⟨hv.ne_zero⟩
  let e:=ZMod.ringEquivOfPrime (𝓞 K ⧸ v.asIdeal) hv (Nat.card_eq_fintype_card.symm)
  intro a
  obtain ⟨b,hb⟩:=e.surjective (Ideal.Quotient.mk v.asIdeal a)
  obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective b
  rw [map_natCast,← map_natCast (Ideal.Quotient.mk _)] at hb
  have he:=Ideal.Quotient.eq.mp hb.symm
  have he' :=(Ideal.smul_mem_pointwise_smul_iff (a:=σ) (S:=v.asIdeal)).mpr he
  have hn (m: ℕ): σ • (m: 𝓞 K) = (m: 𝓞 K):=by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,smul_add,ih,smul_one]
  rw [h,smul_sub,hn] at he'
  change σ • a - a ∈ v.asIdeal
  simpa only [sub_sub_sub_cancel_right] using v.asIdeal.sub_mem he' he

end TameUnits

/- # One new prime above a fresh rational prime,with divisor normalized off S -/

namespace TameUnits
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {S T U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}

def saturation (U: Set (PrimeOf K)):=⋃ σ: Gal(K/ℚ),translate σ '' U

theorem saturation_finite (U: Set (PrimeOf K)) [Finite U]: (saturation U).Finite:=
  Set.finite_iUnion fun _ => (Set.toFinite U).image _

theorem saturation_out {v: PrimeOf K} (hv: v ∉ saturation U) (σ: Gal(K/ℚ)) :
    translate σ v ∉ U:=fun h => hv (Set.mem_iUnion.mpr ⟨σ⁻¹,_,h,translate_inv σ v⟩)

theorem saturation_stable (U: Set (PrimeOf K)): Stable (saturation U):=by
  intro σ v hv
  obtain ⟨τ,w,hw,rfl⟩:=Set.mem_iUnion.mp hv
  exact Set.mem_iUnion.mpr ⟨σ*τ,w,hw,translate_mul _ _ _⟩

theorem subset_saturation (U: Set (PrimeOf K)): U ⊆ saturation U:=
  fun v hv => Set.mem_iUnion.mpr ⟨1,v,hv,translate_one v⟩

structure Fresh (F: Type) [Field F] [NumberField F] [Algebra K F] (bad: Finset ℕ)
    (v: PrimeOf K): Prop where
  degree: v.asIdeal.absNorm.Prime
  avoid: v.asIdeal.absNorm ∉ bad
  above: ∃ w: PrimeOf F,below K w = v ∧ w.asIdeal.absNorm.Prime
  free: ∀ σ: Gal(K/ℚ),translate σ v = v → σ = 1
  good: ∀ σ: Gal(K/ℚ),translate σ v ∉ SunRelativeDensity.ramified K F

structure Mark (S T: Set (PrimeOf K)) (D: Profiles T p) (F: Type)
    [Field F] [NumberField F] [Algebra K F] (bad: Finset ℕ) where
  v: PrimeOf K
  x: Kˣ
  site: Fresh F bad v
  away: ∀ σ: Gal(K/ℚ),translate σ v ∉ T
  positive: 0 < ord v x
  small: ord v x < p
  support: ∀ w ∉ S,w ≠ v → ord w x = 0
  matchesProfile: profile T p x = D

namespace Frame
variable [Finite S] [Finite T] [Finite U] [IsTotallyComplex K]
    (A: Frame hz S) (B: Frame hz T) (h: S ⊆ T)

omit [IsGalois K F] [Finite S] [IsTotallyComplex K] in
include A h in
theorem fresh_power (hu: NoInertia S) {x: Kˣ} (hx: x ∈ extraUnits S T)
    (hc: TrivialOver F (B.symbol (profile T p x))) (hf: B.symbol (profile T p x) ≠ 0)
    (bad: Finset ℕ) :
    Nonempty (Mark S T (profile T p x) F bad):=by
  classical
  let R:=T ∪ SunRelativeDensity.ramified K F
  let: Finite R:=(Set.toFinite T).union (SunRelativeDensity.ramified_finite K F)
  let excluded:=(saturation_finite R).toFinset.image fun v => v.asIdeal.absNorm
  obtain ⟨w,hw,hbad,hv,y,n,hn,hlt,hy,ho,hs⟩:=
    ray_prime hz B.hw B.hs B.pairs hc hf (bad ∪ excluded)
  let v:=below K w
  have hv' : v ∉ saturation R:=fun h' => hbad (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨v,(saturation_finite R).mem_toFinset.mpr h',norm_eq_under_prime (K:=K) hw⟩))
  have hav: v.asIdeal.absNorm.Prime:=(norm_eq_under_prime (K:=K) hw).symm ▸ hw
  have hn' : v.asIdeal.absNorm ∉ bad:=by
    rw [show v.asIdeal.absNorm = _ from norm_eq_under_prime (K:=K) hw]
    exact fun h' => hbad (Finset.mem_union_left _ h')
  have hfree (σ: Gal(K/ℚ)) (he: translate σ v = v): σ = 1:=
    hu v (mt (@h v) hv) σ (degree_one_inertia hav (by rw [translate_ideal,he]))
  have hdiv (u) (hu: u ∈ T) (ho: u ∉ S): (p: ℤ) ∣ ord u y:=by
    have hm: y/x ∈ localPowers u p:=(profile_zero T p _).mp
      (by rw [map_div,div_eq_one]; exact hy) _ hu
    have hd:=local_ord hm
    rwa [ord_div,show ord u x = 0 from hx _ hu ho,sub_zero] at hd
  obtain ⟨z,hz',hz''⟩:=clear_orders A.hs hdiv
  have he:=(hz'' _ hv (mt (@h _) hv)).trans ho
  refine ⟨v,y/z^p,⟨hav,hn',⟨w,rfl,hw⟩,hfree,fun σ e => saturation_out hv' σ (Or.inr e)⟩,
    fun σ e => saturation_out hv' σ (Or.inl e),?_,?_,?_,(profile_div_power _ _ _).trans hy⟩
  · rw [he]; exact_mod_cast hn
  · rw [he]; exact_mod_cast hlt
  · intro u hu hne
    by_cases ht: u ∈ T
    · exact hz' _ ht hu
    exact (hz'' _ ht hu).trans (hs u ht hne)

end Frame
end TameUnits

/- # Extending prescriptions at a finite set of primes -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {S T U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}

structure Data (A: Frame hz S) (B: Frame hz T) (F: Type) [Field F] [Algebra K F]
    (x: Kˣ): Prop where
  stable: Stable S
  unramified: NoInertia S
  inclusion: S ⊆ T
  trivial: profile S p x = 1
  unit: x ∈ extraUnits S T
  nonzero: profile T p x ≠ 1
  compatible: TrivialOver F (B.symbol (profile T p x))

omit [IsGalois ℚ K] in
theorem prescribe_unit [Finite U] (hs: PrincipalOutside S) (h' : T ⊆ U)
    {x: Kˣ} (hx: x ∈ extraUnits S T) (t: PrimeOf K → Kˣ)
    (ht: ∀ v ∈ U,v ∉ T → ord v (t v) = 0) :
    ∃ y ∈ extraUnits S U,profile T p y = profile T p x ∧
      ∀ v ∈ U,v ∉ T → (y: LocalClass v p) = (t v: LocalClass v p):=by
  classical
  let s (v: U):=if v.val ∈ T then x else t v.val
  obtain ⟨a,ha⟩:=approximate s (fun i => depth i.val p + depth i.val p)
  have he (v: U): a/s v ∈ localPowers v.val p:=deep_local (ha v)
  have hs' (v: U) (hv: v.val ∉ S): ord v.val (s v) = 0:=by
    unfold s
    split
    · exact hx _ ‹_› hv
    · exact ht _ v.property ‹_›
  have hd (v) (hv: v ∈ U) (ho: v ∉ S): (p: ℤ) ∣ ord v a:=by
    have hm:=local_ord (he ⟨v,hv⟩)
    rwa [ord_div,hs' ⟨v,hv⟩ ho,sub_zero] at hm
  obtain ⟨z,hz',_⟩:=clear_orders hs hd
  refine ⟨_,hz',?_,?_⟩
  · rw [profile_div_power]
    funext v
    have hm:=he (Set.inclusion h' v)
    rw [show s (Set.inclusion h' v) = x from if_pos v.property] at hm
    exact QuotientGroup.eq_iff_div_mem.mpr hm
  · intro v hv ho
    have hm:=he ⟨v,hv⟩
    rw [show s ⟨v,hv⟩ = t v from if_neg ho] at hm
    exact (congrFun (profile_div_power (p:=p) U a z) ⟨v,hv⟩).trans
      (QuotientGroup.eq_iff_div_mem.mpr hm)

variable [Finite S] [Finite T] [Finite U] [IsTotallyComplex K]
    {A: Frame hz S} {B: Frame hz T} {x: Kˣ}

theorem Data.extend (d: Data A B F x) (bad: Finset ℕ) (h: T ⊆ U)
    (hr: ∀ v ∈ U,v ∉ T → v ∉ SunRelativeDensity.ramified K F)
    (t: PrimeOf K → Kˣ) (ht: ∀ v ∈ U,v ∉ T → ord v (t v) = 0) :
    ∃ M: Mark S T (profile T p x) F bad,(∀ σ,translate σ M.v ∉ U) ∧
      ∀ v ∈ U,v ∉ T → (M.x: LocalClass v p) = (t v: LocalClass v p):=by
  obtain ⟨C⟩:=B.extend h
  obtain ⟨y,hy,he,hh⟩:=prescribe_unit (p:=p) A.hs h d.unit t ht
  have hy' : y ∈ extraUnits T U:=fun v hv ho => hy v hv (mt (@d.inclusion v) ho)
  have hc:=B.trivial_extension C h hy' hr (by rw [he]; exact d.compatible)
  have hf: C.symbol (profile U p y) ≠ 0:=by
    apply A.nontrivial C (d.inclusion.trans h) ((profile_restrict d.inclusion he).trans d.trivial)
    · intro v hv ho
      rw [hy _ hv ho]
      exact dvd_zero _
    · intro e
      apply d.nonzero
      rw [← he]
      exact funext fun v => congrFun e (Set.inclusion h v)
  obtain ⟨M⟩:=A.fresh_power C (d.inclusion.trans h) d.unramified hy hc hf bad
  refine ⟨⟨M.v,M.x,M.site,fun σ hv => M.away σ (h hv),M.positive,M.small,M.support,
    (profile_restrict h M.matchesProfile).trans he⟩,M.away,?_⟩
  intro v hv ho
  exact (congrFun M.matchesProfile ⟨v,hv⟩).trans (hh v hv ho)

end TameUnits

/- # Self and cross residues at a family of marked primes -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] {S T: Set (PrimeOf K)} {p: ℕ} [hp: Fact p.Prime] {ζ: K}
    {hz: IsPrimitiveRoot ζ p}

def Apart (v w: PrimeOf K): Prop:=∀ σ: Gal(K/ℚ),translate σ v ≠ w

namespace Apart
variable {v w: PrimeOf K}
theorem symm (h: Apart v w): Apart w v:=by
  intro σ he
  exact h σ⁻¹ (by rw [← he,translate_inv])

theorem ne (h: Apart v w): v ≠ w:=fun e => h 1 ((translate_one v).trans e)

theorem disjoint (h: Apart v w) (σ τ: Gal(K/ℚ)): translate σ v ≠ translate τ w:=by
  intro he
  exact h (τ⁻¹*σ) (by rw [translate_mul,he,translate_inv])

end Apart

namespace Mark
variable {D: Profiles T p} {bad: Finset ℕ}
    (M N: Mark S T D F bad)

theorem outside: M.v ∉ T:=by simpa using M.away 1

theorem moved {σ: Gal(K/ℚ)} (h: σ ≠ 1): translate σ M.v ≠ M.v:=mt (M.site.free _) h

theorem orbit_inj: Function.Injective (fun σ: Gal(K/ℚ) => translate σ M.v):=by
  intro σ τ he
  exact (inv_mul_eq_one.mp (M.site.free (τ⁻¹*σ)
    (by rw [translate_mul,show translate σ M.v = translate τ M.v from he,translate_inv]))).symm

noncomputable def link (hz: IsPrimitiveRoot ζ p) (σ: Gal(K/ℚ)): ZMod p:=
  (residueLog hz M.v (onUnits σ N.x)).toAdd

variable [Finite T] [IsTotallyComplex K]

noncomputable def score (B: Frame hz T): ZMod p:=(ord M.v M.x: ZMod p) * B.weight M.v

omit [Finite T] [IsTotallyComplex K] in
theorem order_ne: (ord M.v M.x: ZMod p) ≠ 0:=by
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun h => M.small.not_ge (Int.le_of_dvd M.positive h)

theorem score_ne (B: Frame hz T): M.score B ≠ 0:=mul_ne_zero M.order_ne (B.weight_ne _)

omit [Finite T] [IsTotallyComplex K] in
theorem plain: M.x ∈ extraUnits S T:=
  fun w hw ho => M.support w ho (fun e => M.outside (e ▸ hw))

omit [Finite T] [IsTotallyComplex K] in
theorem shifted_support (hs: Stable S) (σ: Gal(K/ℚ)) (w: PrimeOf K)
    (hw: w ∉ S) (hne: w ≠ translate σ M.v): ord w (onUnits σ M.x) = 0:=by
  have he: translate σ (translate σ⁻¹ w) = w:=by rw [← translate_mul,mul_inv_cancel,translate_one]
  have hh:=ord_translate σ (translate σ⁻¹ w) M.x
  rw [he] at hh
  refine hh.trans (M.support _ (hs.out _ hw) ?_)
  intro e
  exact hne (he.symm.trans (congrArg _ e))

omit [Finite T] [IsTotallyComplex K] in
theorem shifted_trivial (hs: Stable S) (h: S ⊆ T) (hD: ∀ i: T,i.val ∈ S → D i = 1)
    (σ: Gal(K/ℚ)) (w: PrimeOf K) (hw: w ∈ S): onUnits σ M.x ∈ localPowers w p:=by
  have hh:=hs σ⁻¹ w hw
  have hr: M.x ∈ localPowers (translate σ⁻¹ w) p:=(QuotientGroup.eq_one_iff _).mp
    ((congrFun M.matchesProfile ⟨_,h hh⟩).trans (hD _ hh))
  have hc:=local_translate σ hr
  rwa [← translate_mul,mul_inv_cancel,translate_one] at hc

end Mark
end TameUnits

/- # Arbitrary prescribed residues against an earlier family -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {S T: Set (PrimeOf K)} {p: ℕ} [hp: Fact p.Prime] {ζ: K}
    {hz: IsPrimitiveRoot ζ p} {v: PrimeOf K}

theorem realize_log (hz: IsPrimitiveRoot ζ p) (ht: v.valuation K (p: K) = 1) (a: ZMod p) :
    ∃ x: Kˣ,ord v x = 0 ∧ (residueLog hz v x).toAdd = a:=by
  obtain ⟨y,hy,hn⟩:=nonpower_at hz ht
  let n:=a/(residueLog hz v y).toAdd
  refine ⟨y^n.val,by rw [ord_pow,hy,mul_zero],?_⟩
  rw [map_pow,toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
  exact div_mul_cancel₀ _ hn

theorem log_class (hz: IsPrimitiveRoot ζ p) (ht: v.valuation K (p: K) = 1)
    {x y: Kˣ} (hx: ord v x = 0) (hy: ord v y = 0)
    (he: (x: LocalClass v p) = y): residueLog hz v x = residueLog hz v y:=by
  rw [← div_eq_one,← map_div]
  exact (log_iff hz ht (by rw [ord_div,hx,hy,sub_zero])).mpr (QuotientGroup.eq_iff_div_mem.mp he)

variable [IsGalois ℚ K] [IsGalois K F] [IsTotallyComplex K] [Finite S] [Finite T]
    {A: Frame hz S} {B: Frame hz T} {x: Kˣ} {bad: Finset ℕ}

theorem Data.prescribe (d: Data A B F x)
    {ι: Type} [Finite ι] (m: ι → Mark S T (profile T p x) F bad)
    (hs: ∀ i j,i ≠ j → Apart (m i).v (m j).v)
    (c: ι → Gal(K/ℚ) → ZMod p) :
    ∃ N: Mark S T (profile T p x) F bad,∀ i,Apart (m i).v N.v ∧
      ∀ σ,(m i).link N hz σ = c i σ:=by
  classical
  let P (u: ι × Gal(K/ℚ)):=translate u.2⁻¹ (m u.1).v
  have hin: Function.Injective P:=by
    rintro ⟨i,σ⟩ ⟨j,τ⟩ he
    by_cases h: i = j
    · subst j
      exact Prod.ext rfl (inv_injective ((m i).orbit_inj he))
    exact False.elim ((hs i j h).disjoint _ _ he)
  let U:=T ∪ Set.range P
  let: Finite U:=(Set.toFinite T).union (Set.finite_range P)
  have h: T ⊆ U:=Set.subset_union_left
  have hout (u): P u ∉ T:=(m u.1).away _
  have hr (w) (hw: w ∈ U) (ho: w ∉ T): w ∉ SunRelativeDensity.ramified K F:=by
    obtain ⟨u,rfl⟩:=hw.resolve_left ho
    exact (m u.1).site.good _
  choose y hy he using fun (i: ι) σ => realize_log hz (B.tame (m i).outside) (c i σ)
  let t:=Function.extend P (fun u => onUnits u.2⁻¹ (y u.1 u.2)) (fun _ => (1: Kˣ))
  have ht (u): t (P u) = onUnits u.2⁻¹ (y u.1 u.2):=hin.extend_apply _ _ _
  have hu (w) (hw: w ∈ U) (ho: w ∉ T): ord w (t w) = 0:=by
    obtain ⟨u,rfl⟩:=hw.resolve_left ho
    rw [ht,ord_translate]; exact hy _ _
  obtain ⟨N,hN,hval⟩:=d.extend bad h hr t hu
  refine ⟨N,fun i => ?_⟩
  have hsep: Apart (m i).v N.v:=by
    intro σ e
    have hm: N.v ∉ U:=by simpa using hN 1
    exact hm (Or.inr ⟨(i,σ⁻¹),by simpa [P] using e⟩)
  refine ⟨hsep,fun σ => ?_⟩
  have hm:=hval (P (i,σ)) (Or.inr (Set.mem_range_self _)) (hout _)
  rw [ht] at hm
  have hl:=local_translate σ (QuotientGroup.eq_iff_div_mem.mp hm)
  change onUnits σ (N.x/onUnits σ⁻¹ (y i σ)) ∈ localPowers (translate σ (translate σ⁻¹ (m i).v)) p at hl
  rw [map_div,← units_mul,← translate_mul,mul_inv_cancel,translate_one] at hl
  have hn:=N.shifted_support d.stable σ _ (fun hw => (m i).outside (d.inclusion hw))
    (Ne.symm (hsep.symm σ))
  have he' :=log_class hz (B.tame (m i).outside) hn (hy i σ) (QuotientGroup.eq_iff_div_mem.mpr hl)
  rw [Mark.link,he',he]

end TameUnits

/- # Locality for two units at an extra prime -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K: Type} [Field K] [NumberField K] {S U: Set (PrimeOf K)}
    {p: ℕ} [hp: Fact p.Prime] {ζ: K} {hz: IsPrimitiveRoot ζ p}

omit hp in
theorem slots [Fintype U] (x: Kˣ) :
    profile U p x = ∏ v: U,slot U p v.val x:=by
  classical
  funext i
  let e: Profiles U p →* LocalClass i.val p:=
    { toFun:=fun y => y i
      map_one' :=rfl
      map_mul' _ _:=rfl }
  change (x: LocalClass i.val p) = e (∏ v: U,slot U p v.val x)
  rw [map_prod,Finset.prod_eq_single i]
  · exact (slot_at x i.property).symm
  · intro j _ h
    exact slot_other x (u:=i) (fun h' => h (Subtype.ext h'.symm))
  · simp

namespace Frame
variable (A: Frame hz S) (B: Frame hz U) (h: S ⊆ U)
    [Finite S] [Finite U] [IsTotallyComplex K]

omit [IsTotallyComplex K] [Finite U] in
theorem sum_slots [Fintype U] (x: Kˣ) (a: U.unit K) :
    B.value x a = ∑ v: U,B.symbol (slot U p v.val x) (cls p a):=by
  rw [value,slots,symbol,QuotientGroup.mk_prod,ofMul_prod,map_sum,LinearMap.sum_apply]
  rfl

include A h in
theorem one_extra {v: PrimeOf K} (hv: v ∈ U) (x: Kˣ) (a: U.unit K)
    (hl: ∀ w ∈ S,a.val ∈ localPowers w p)
    (hu: ∀ w ∈ U,w ∉ S → w ≠ v → ord w a.val = 0 ∧ ord w x = 0) :
    B.value x a = B.symbol (slot U p v x) (cls p a):=by
  classical
  let: Fintype U:=Fintype.ofFinite _
  rw [B.sum_slots,Finset.sum_eq_single (⟨v,hv⟩: U)]
  · intro w _ hn
    by_cases hw: w.val ∈ S
    · apply B.locality
      intro i
      by_cases he: i.val = w.val
      · exact Or.inr (hl _ (he.symm ▸ hw))
      exact Or.inl (slot_other x he)
    obtain ⟨d,_,he⟩:=A.slot_rule B h w.property hw
    obtain ⟨ha,hx⟩:=hu _ w.property hw (fun e => hn (Subtype.ext e))
    rw [he x hx,ha,Int.cast_zero,mul_zero]
  · simp

end Frame
end TameUnits

/- # The same multiplier works against every disjoint marked prime -/

namespace TameUnits.Data
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] {S T: Set (PrimeOf K)} {p: ℕ} [hp: Fact p.Prime] {ζ: K}
    {hz: IsPrimitiveRoot ζ p} {A: Frame hz S} {B: Frame hz T} {x: Kˣ} {bad: Finset ℕ}
    [Finite S] [Finite T] [IsTotallyComplex K]
    (d: Data A B F x) (M: Mark S T (profile T p x) F bad)

include d in
theorem detected: direction hz T M.v ≠ 0:=by
  intro hn
  apply A.nontrivial B d.inclusion d.trivial (fun v hv ho => by
    rw [d.unit v hv ho]; exact dvd_zero _) d.nonzero
  ext u
  obtain ⟨a,rfl⟩:=cls_surj p u
  have he:=B.single_sum (x:=M.x) a M.outside
    (fun w hw => M.support _ (fun h => hw (d.inclusion h)))
  rw [Frame.value,M.matchesProfile] at he
  have hz' : (residueLog hz M.v a.val).toAdd = 0:=DFunLike.congr_fun hn (cls p a)
  rw [he,hz',mul_zero,mul_zero]; rfl

include d in
theorem cross_weight (σ: Gal(K/ℚ)) :
    ∃ c: ZMod p,c ≠ 0 ∧ ∀ N: Mark S T (profile T p x) F bad,
      N.v ≠ translate σ M.v → N.score B * N.link M hz σ =
        c * (residueLog hz (translate σ M.v) N.x).toAdd:=by
  classical
  let v:=translate σ M.v
  let U:=insert v T
  let: Finite U:=(Set.toFinite T).insert v
  have h: T ⊆ U:=Set.subset_insert _ _
  have hu:=d.inclusion.trans h
  have hv: v ∈ U:=Set.mem_insert _ _
  have ho: v ∉ S:=fun he => M.away σ (d.inclusion he)
  obtain ⟨C⟩:=B.extend h
  obtain ⟨c,hc,he⟩:=B.weight_change C h
  obtain ⟨e,he',hr⟩:=A.slot_rule C hu hv ho
  have hmem: onUnits σ M.x ∈ U.unit K:=ord_criterion.mpr (fun w hw =>
    M.shifted_support d.stable σ w (fun a => hw (hu a)) (fun eq => hw (eq.symm ▸ hv)))
  let a: U.unit K:=⟨_,hmem⟩
  have hlo (w) (hw: w ∈ S): a.val ∈ localPowers w p:=
    M.shifted_trivial d.stable d.inclusion
      (fun i hi => congrFun d.trivial ⟨i.val,hi⟩) σ w hw
  refine ⟨c*e*(ord M.v M.x: ZMod p),mul_ne_zero (mul_ne_zero hc he') M.order_ne,?_⟩
  intro N hne
  have hN: N.v ∉ U:=fun h' => (Set.mem_insert_iff.mp h').elim hne N.outside
  have hn: ord v N.x = 0:=N.support _ ho (Ne.symm hne)
  have hzero (w) (hw: w ∈ U) (ho' : w ∉ S) (hn: w ≠ v) :
      ord w a.val = 0 ∧ ord w N.x = 0:=
    ⟨M.shifted_support d.stable σ w ho' hn,
     N.support _ ho' (fun eq => hN (eq ▸ hw))⟩
  have hcm:=C.single_sum (x:=N.x) a hN
    (fun w hw => N.support _ (fun e => hw (hu e)))
  rw [A.one_extra C hu hv _ a hlo hzero,hr _ hn] at hcm
  have hao: ord v a.val = ord M.v M.x:=ord_translate σ _ _
  rw [hao] at hcm
  rw [Mark.score,he _ hN (d.detected N),Mark.link]
  change (ord N.v N.x: ZMod p) * (c * C.weight N.v) * (residueLog hz N.v a.val).toAdd =
    c*e*(ord M.v M.x: ZMod p)*(residueLog hz v N.x).toAdd
  linear_combination -c * hcm

end TameUnits.Data

/- # Reversing cross residues and eliminating involutions -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] {S T: Set (PrimeOf K)} {p: ℕ} [hp: Fact p.Prime] {ζ: K}
    {hz: IsPrimitiveRoot ζ p} {A: Frame hz S} {B: Frame hz T} {x: Kˣ} {bad: Finset ℕ}

theorem vanish_translate (hz: IsPrimitiveRoot ζ p) (σ: Gal(K/ℚ)) {v: PrimeOf K}
    (ht: v.valuation K (p: K) = 1) {y: Kˣ} (hy: ord (translate σ v) y = 0) :
    (residueLog hz v (onUnits σ⁻¹ y)).toAdd = 0 ↔ y ∈ localPowers (translate σ v) p:=by
  have ho:=ord_translate σ⁻¹ (translate σ v) y
  rw [translate_inv,hy] at ho
  change residueLog hz v (onUnits σ⁻¹ y) = 1 ↔ _
  rw [log_iff hz ht ho]
  have he:=local_translate_iff (p:=p) (x:=y) (v:=translate σ v) σ⁻¹
  rwa [translate_inv] at he

namespace Data
variable [Finite S] [Finite T] [IsTotallyComplex K]
    (d: Data A B F x) (M N: Mark S T (profile T p x) F bad)

include d in
theorem cross_cancel (ha: Apart M.v N.v) (hscore: M.score B = N.score B)
    {σ: Gal(K/ℚ)} (hn: σ ≠ 1)
    (he: M.link M hz σ⁻¹ + M.link N hz σ⁻¹ = 0) :
    M.link M hz σ + N.link M hz σ = 0:=by
  obtain ⟨c,hc,hr⟩:=d.cross_weight M σ
  have hu: translate σ M.v ∉ S:=fun h => M.away σ (d.inclusion h)
  have ho: ord (translate σ M.v) (M.x*N.x) = 0:=by
    rw [ord_mul,M.support _ hu (M.moved hn),N.support _ hu (ha σ),zero_add]
  have ht:=B.tame M.outside
  have hl:=(vanish_translate hz σ ht ho).mp (by rw [map_mul,map_mul,toAdd_mul]; exact he)
  apply mul_left_cancel₀ (M.score_ne B)
  rw [mul_zero,mul_add,hr M (Ne.symm (M.moved hn)),hscore,hr N (Ne.symm (ha σ)),
      ← mul_add,← toAdd_mul,← map_mul,(log_iff hz (tame_translate σ ht) ho).mpr hl,
      toAdd_one,mul_zero]

variable {η: K} {hη: IsPrimitiveRoot η 2} {C: Frame hη S} {D: Frame hη T}
    (e: Data C D F x) (P Q: Mark S T (profile T 2 x) F bad)

include e in
theorem quadratic_symmetry (σ: Gal(K/ℚ)) (hn: Q.v ≠ translate σ P.v) :
    Q.link P hη σ = P.link Q hη σ⁻¹:=by
  obtain ⟨c,hc,hr⟩:=e.cross_weight P σ
  have he:=hr Q hn
  rw [two_nonzero _ (Q.score_ne D),two_nonzero _ hc,one_mul,one_mul] at he
  have hS: translate σ P.v ∉ S:=fun h => P.away σ (e.inclusion h)
  have hl:=log_conjugate σ⁻¹ hη (D.tame (P.away σ)) (Q.support _ hS (Ne.symm hn))
  rw [translate_inv] at hl
  rw [he,← hl]
  rfl

include e in
theorem quadratic_self {σ: Gal(K/ℚ)} (hn: σ ≠ 1) (hi: σ = σ⁻¹) :
    P.link P hη σ = 0:=by
  have hi' : σ^2 = 1:=by rw [sq]; exact (congrArg (σ * ·) hi).trans (mul_inv_cancel σ)
  have ho: ord P.v P.x = 1:=by
    have h:=P.positive
    have h' :=P.small
    omega
  have hS: P.v ∉ S:=fun h => P.outside (e.inclusion h)
  have hs:=(profile_restrict e.inclusion P.matchesProfile).trans e.trivial
  have he:=C.involution e.stable e.unramified hS hi' (P.moved hn) ho P.support hs
  have hu:=P.support _ (e.stable.out _ hS) (P.moved hn)
  have hl:=log_conjugate σ⁻¹ hη (D.tame (P.away σ)) hu
  rw [translate_inv,he,← hi] at hl
  exact hl

end Data
end TameUnits

/- # Selecting successive occurrences of the same color -/

namespace TameUnits

theorem repeat_color {Y: Type} [Finite Y] (c: ℕ → Y) :
    ∃ i j k: ℕ,i < j ∧ j < k ∧ c i = c j ∧ c j = c k ∧
      (∀ m,i < m → m < j → c m ≠ c i) ∧ (∀ m,j < m → m < k → c m ≠ c j):=by
  classical
  obtain ⟨y,hy⟩:=Finite.exists_infinite_fiber c
  have hm: (c ⁻¹' {y}).Infinite:=Set.infinite_coe_iff.mp hy
  have next (i: ℕ): ∃ j,i < j ∧ c j = y:=by
    obtain ⟨j,hj,hle⟩:=hm.exists_gt i
    exact ⟨j,hle,hj⟩
  obtain ⟨i,_,hi⟩:=next 0
  let j:=Nat.find (next i)
  let k:=Nat.find (next j)
  obtain ⟨hij,hj⟩: i < j ∧ c j = y:=Nat.find_spec (next i)
  obtain ⟨hjk,hk⟩: j < k ∧ c k = y:=Nat.find_spec (next j)
  exact ⟨i,j,k,hij,hjk,hi.trans hj.symm,hj.trans hk.symm,
    fun m h h' e => Nat.find_min (next i) h' ⟨h,e.trans hi⟩,
    fun m h h' e => Nat.find_min (next j) h' ⟨h,e.trans hj⟩⟩

theorem matched_triple {M Y Z: Type} [Finite Y] (c: M → Y) (E: M → M → Z) (R: M → M → Prop)
    (symm: ∀ x y,R x y → R y x)
    (grow: ∀ (n: ℕ) (m: Fin n → M),(∀ i j,i ≠ j → R (m i) (m j)) →
      ∀ t: Fin n → Z,∃ y,∀ i,R (m i) y ∧ E (m i) y = t i)
    (f g: M → Z) :
    ∃ a b d,R a b ∧ R a d ∧ R b d ∧ c a = c b ∧ c b = c d ∧
      E a b = f a ∧ E a d = g a ∧ E b d = f b:=by
  classical
  have: Nonempty M:=by
    obtain ⟨y,_⟩:=grow 0 Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
    exact ⟨y⟩
  let earlier (n: ℕ) (m: Fin n → M) (i: Fin n):=∃ j: Fin n,i < j ∧ c (m j) = c (m i)
  let t (n: ℕ) (m: Fin n → M) (i: Fin n):=if earlier n m i then g (m i) else f (m i)
  choose! F hF using fun (n: ℕ) (m: Fin n → M) h => grow n m h (t n m)
  let step (n: ℕ) (u: ∀ j,j < n → M):=F n (fun i => u i.val i.isLt)
  let X:=Nat.strongRec (motive:=fun _ => M) step
  have he (n: ℕ): X n = F n (fun i => X i.val):=Nat.strongRec_eq _ _
  have hs (n: ℕ): ∀ i < n,R (X i) (X n):=by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      rw [he n]
      refine (hF n (fun j => X j.val) ?_ ⟨i,hi⟩).1
      intro j k hne
      rcases lt_or_gt_of_ne hne with h|h
      · exact ih k.val k.isLt _ h
      · exact symm _ _ (ih j.val j.isLt _ h)
  have hr (n: ℕ) (i: Fin n): E (X i.val) (X n) = t n (fun j => X j.val) i:=by
    rw [he n]
    refine (hF n (fun j => X j.val) ?_ i).2
    intro j k hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hs k.val _ h
    · exact symm _ _ (hs j.val _ h)
  obtain ⟨i,j,k,hij,hjk,h₁,h₂,h₃,h₄⟩:=repeat_color (fun n => c (X n))
  refine ⟨X i,X j,X k,hs j i hij,hs k i (hij.trans hjk),hs k j hjk,h₁,h₂,?_,?_,?_⟩
  · exact (hr j ⟨i,hij⟩).trans (if_neg (by
      rintro ⟨m,hm,hc⟩
      exact h₃ m.val hm m.isLt hc))
  · exact (hr k ⟨i,hij.trans hjk⟩).trans (if_pos ⟨⟨j,hjk⟩,hij,h₁.symm⟩)
  · exact (hr k ⟨j,hjk⟩).trans (if_neg (by
      rintro ⟨m,hm,hc⟩
      exact h₄ m.val hm m.isLt hc))

end TameUnits

/- # Cancellation on the conjugates of the supporting primes -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] {S T: Set (PrimeOf K)} {p: ℕ} [hp: Fact p.Prime] {ζ: K}
    {hz: IsPrimitiveRoot ζ p} {A: Frame hz S} {B: Frame hz T} {x: Kˣ} {bad: Finset ℕ}

def CyclicSupport (S T: Set (PrimeOf K)) (p: ℕ) (F: Type) [Field F] [NumberField F]
    [Algebra K F] (bad: Finset ℕ) (z: Kˣ): Prop:=
  ∀ v ∉ S,ord v z ≠ 0 → Fresh F bad v ∧ 0 < ord v z ∧ ord v z < p ∧
    ∀ σ: Gal(K/ℚ),translate σ v ∉ T ∧ (σ ≠ 1 → z ∈ localPowers (translate σ v) p)

theorem Data.product (d: Data A B F x)
    (L: Finset (Mark S T (profile T p x) F bad))
    (hs: ∀ M ∈ L,∀ N ∈ L,M ≠ N → Apart M.v N.v)
    (hc: ∀ M ∈ L,∀ σ: Gal(K/ℚ),σ ≠ 1 → ∑ N ∈ L,M.link N hz σ = 0) :
    ∃ z: Kˣ,profile T p z = (profile T p x)^L.card ∧ CyclicSupport S T p F bad z:=by
  classical
  let z:=∏ M ∈ L,M.x
  have hprof: profile T p z = (profile T p x)^L.card:=by
    unfold z
    rw [map_prod,← Finset.prod_const]
    exact Finset.prod_congr rfl fun M _ => M.matchesProfile
  refine ⟨z,hprof,?_⟩
  intro v hv hn
  obtain ⟨M,hM,rfl⟩: ∃ M ∈ L,M.v = v:=by
    by_contra! h
    apply hn
    rw [show z = ∏ M ∈ L,M.x from rfl,ord_prod]
    exact Finset.sum_eq_zero fun N hN => N.support _ hv (Ne.symm (h N hN))
  have ho: ord M.v z = ord M.v M.x:=by
    unfold z
    rw [ord_prod,Finset.sum_eq_single_of_mem M hM]
    exact fun N hN hne => N.support _ hv (hs M hM N hN hne.symm).ne
  refine ⟨M.site,ho.symm ▸ M.positive,ho.symm ▸ M.small,fun σ => ⟨M.away _,fun hσ => ?_⟩⟩
  have ht: ord (translate σ M.v) z = 0:=by
    unfold z
    rw [ord_prod]
    refine Finset.sum_eq_zero fun N hN => N.support _ (d.stable.out σ hv) ?_
    by_cases he: M = N
    · subst N; exact M.moved hσ
    exact hs M hM N hN he σ
  apply (vanish_translate hz σ (B.tame M.outside) ht).mp
  unfold z
  rw [map_prod,map_prod,toAdd_prod]
  exact hc M hM _ (inv_ne_one.mpr hσ)

theorem mark_ne {D: Profiles T p} {M N: Mark S T D F bad} (h: Apart M.v N.v): M ≠ N:=
  fun he => h.ne (congrArg Mark.v he)

end TameUnits

/- # Matched pairs and the odd-prime correction -/

namespace TameUnits.Data
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {S T: Set (PrimeOf K)} {p: ℕ} [hp: Fact p.Prime] {ζ: K}
    {hz: IsPrimitiveRoot ζ p} {A: Frame hz S} {B: Frame hz T} {x: Kˣ}
    [Finite S] [Finite T] [IsTotallyComplex K]
    (d: Data A B F x) (bad: Finset ℕ)

include d in
theorem matched
    (f g: Mark S T (profile T p x) F bad → Gal(K/ℚ) → ZMod p) :
    ∃ a b c: Mark S T (profile T p x) F bad,
      Apart a.v b.v ∧ Apart a.v c.v ∧ Apart b.v c.v ∧
      (a.score B = b.score B ∧ a.link a hz = b.link b hz) ∧
      (b.score B = c.score B ∧ b.link b hz = c.link c hz) ∧
      a.link b hz = f a ∧ a.link c hz = g a ∧ b.link c hz = f b:=by
  let M:=Mark S T (profile T p x) F bad
  let C (a: M):=(a.score B,a.link a hz)
  let E (a b: M):=a.link b hz
  let R (a b: M):=Apart a.v b.v
  have h (n: ℕ) (m: Fin n → M) (hs: ∀ i j,i ≠ j → R (m i) (m j))
      (t: Fin n → Gal(K/ℚ) → ZMod p): ∃ y,∀ i,R (m i) y ∧ E (m i) y = t i:=by
    obtain ⟨y,hy⟩:=d.prescribe m hs t
    exact ⟨y,fun i => ⟨(hy i).1,funext (hy i).2⟩⟩
  obtain ⟨a,b,c,ha,hb,hc,h₁,h₂,hab,hac,hbc⟩:=
    matched_triple C E R (fun _ _ h => Apart.symm h) h f g
  exact ⟨a,b,c,ha,hb,hc,Prod.mk.inj h₁,Prod.mk.inj h₂,hab,hac,hbc⟩

include d in
theorem twice: ∃ z: Kˣ,profile T p z = (profile T p x)^2 ∧ CyclicSupport S T p F bad z:=by
  classical
  let f (a: Mark S T (profile T p x) F bad):=fun σ => -a.link a hz σ
  obtain ⟨a,b,_,hab,_,_,⟨hs,hl⟩,_,he,_,_⟩:=d.matched bad f f
  have hn:=mark_ne hab
  let L: Finset (Mark S T (profile T p x) F bad):={a,b}
  have hL (m): m ∈ L ↔ m = a ∨ m = b:=by simp [L]
  have hsep: ∀ M ∈ L,∀ N ∈ L,M ≠ N → Apart M.v N.v:=by
    intro M hM N hN h
    rcases (hL M).mp hM with rfl|rfl <;> rcases (hL N).mp hN with rfl|rfl
    · contradiction
    · exact hab
    · exact hab.symm
    · contradiction
  have hrel (σ): a.link a hz σ + a.link b hz σ = 0:=by rw [he]; exact add_neg_cancel _
  have hsum (M) (hM: M ∈ L) (σ: Gal(K/ℚ)) (hσ: σ ≠ 1) :
      ∑ N ∈ L,M.link N hz σ = 0:=by
    rw [show L = {a,b} from rfl,Finset.sum_pair hn]
    rcases (hL M).mp hM with eq|eq <;> subst M
    · exact hrel σ
    · rw [← hl,add_comm]
      exact d.cross_cancel a b hab hs hσ (hrel _)
  have hr:=d.product L hsep hsum
  rwa [show L.card = 2 by simp [L,hn]] at hr

omit [IsGalois K F] [Finite S] [Finite T] [IsTotallyComplex K] in
theorem powered (d: Data A B F x) (n: ℕ) (hn: profile T p (x^n) ≠ 1) :
    Data A B F (x^n):=by
  refine ⟨d.stable,d.unramified,d.inclusion,by rw [map_pow,d.trivial,one_pow],
    (extraUnits S T).pow_mem d.unit n,hn,?_⟩
  intro a y hy
  have h:=d.compatible a y hy
  rw [Frame.symbol] at h
  rw [map_pow,Frame.symbol,QuotientGroup.mk_pow,ofMul_pow,map_nsmul,LinearMap.smul_apply,
    h,smul_zero]

include d in
theorem odd_prime (ho: p ≠ 2) :
    ∃ z: Kˣ,profile T p z = profile T p x ∧ CyclicSupport S T p F bad z:=by
  have hodd:=hp.out.odd_of_ne_two ho
  obtain ⟨m,hm⟩:=hodd
  have he: (profile T p (x^(m+1)))^2 = profile T p x:=by
    rw [map_pow,← pow_mul,show (m+1)*2 = p+1 by omega,pow_succ,profiles_pow,one_mul]
  have hn: profile T p (x^(m+1)) ≠ 1:=by
    intro h
    exact d.nonzero (by rw [← he,h,one_pow])
  have hr:=(d.powered (m+1) hn).twice bad
  rwa [he] at hr

end TameUnits.Data

/- # A matched triple for the quadratic correction -/

namespace TameUnits.Data
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {S T: Set (PrimeOf K)} {ζ: K}
    {hz: IsPrimitiveRoot ζ 2} {A: Frame hz S} {B: Frame hz T} {x: Kˣ}
    [Finite S] [Finite T] [IsTotallyComplex K]

theorem quadratic (d: Data A B F x) (bad: Finset ℕ) :
    ∃ z: Kˣ,profile T 2 z = profile T 2 x ∧ CyclicSupport S T 2 F bad z:=by
  classical
  let: LinearOrder Gal(K/ℚ):=linearOrderOfSTO WellOrderingRel
  let M:=Mark S T (profile T 2 x) F bad
  let f (a: M) (σ: Gal(K/ℚ)):=if σ < σ⁻¹ then a.link a hz σ else 0
  let g (a: M) (σ: Gal(K/ℚ)):=if σ⁻¹ < σ then a.link a hz σ else 0
  obtain ⟨a,b,c,hab,hac,hbc,⟨_,h₁⟩,⟨_,h₂⟩,eab,eac,ebc⟩:=d.matched bad f g
  have hn:=mark_ne hab
  have hn' :=mark_ne hac
  have hn'' :=mark_ne hbc
  let L: Finset M:={a,b,c}
  have hL (m): m ∈ L ↔ m = a ∨ m = b ∨ m = c:=by simp [L]
  have hsep: ∀ m ∈ L,∀ n ∈ L,m ≠ n → Apart m.v n.v:=by
    intro m hm n hh h
    rcases (hL m).mp hm with e|e|e <;> subst m <;>
      rcases (hL n).mp hh with e|e|e <;> subst n
    · contradiction
    · exact hab
    · exact hac
    · exact hab.symm
    · contradiction
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · contradiction
  have hsum (m: M) (hm: m ∈ L) (σ: Gal(K/ℚ)) (hσ: σ ≠ 1) :
      ∑ n ∈ L,m.link n hz σ = 0:=by
    have hself:=d.quadratic_symmetry a a σ (Ne.symm (a.moved hσ))
    have hba:=d.quadratic_symmetry a b σ (Ne.symm (hab σ))
    have hca:=d.quadratic_symmetry a c σ (Ne.symm (hac σ))
    have hcb:=d.quadratic_symmetry b c σ (Ne.symm (hbc σ))
    have hfg: f a σ + g a σ = a.link a hz σ:=by
      unfold f g
      rcases lt_trichotomy σ σ⁻¹ with lt|eq|gt
      · rw [if_pos lt,if_neg lt.not_gt,add_zero]
      · have he:=d.quadratic_self a hσ eq
        simp [he]
      · rw [if_neg gt.not_gt,if_pos gt,zero_add]
    have h₃: f b = f a:=by unfold f; rw [h₁]
    have hf: f a σ⁻¹ = g a σ:=by unfold f g; rw [inv_inv,← hself]
    have hg: g a σ⁻¹ = f a σ:=by unfold f g; rw [inv_inv,← hself]
    rw [eab,hf] at hba
    rw [eac,hg] at hca
    rw [ebc,h₃,hf] at hcb
    have hs: a.link a hz σ + (f a σ + g a σ) = 0:=by rw [hfg,two_add]
    rw [show L = {a,b,c} from rfl,Finset.sum_insert (by simp [hn,hn']),Finset.sum_pair hn'']
    rcases (hL m).mp hm with e|e|e <;> subst m
    · rwa [eab,eac]
    · rw [hba,ebc,h₃,← h₁,← add_assoc,add_comm (g a σ),add_assoc,add_comm (g a σ)]
      exact hs
    · rw [hca,hcb,← h₂,← h₁,add_comm (g a σ),← add_assoc,add_comm (f a σ),add_assoc]
      exact hs
  have hr:=d.product L hsep hsum
  have hcard: L.card = 3:=by simp [L,hn,hn',hn'']
  rwa [hcard,show (3: ℕ) = 2 + 1 from rfl,pow_succ,profiles_pow,one_mul] at hr

theorem cyclic {p: ℕ} [Fact p.Prime] {hz' : IsPrimitiveRoot ζ p}
    {A' : Frame hz' S} {B' : Frame hz' T} (d: Data A' B' F x) (bad: Finset ℕ) :
    ∃ z: Kˣ,profile T p z = profile T p x ∧ CyclicSupport S T p F bad z:=by
  by_cases hp: p = 2
  · subst p
    exact d.quadratic bad
  exact d.odd_prime bad hp

end TameUnits.Data

/- # The cyclic correction theorem for Kummer classes -/

namespace TameUnits
open NumberField IsDedekindDomain
variable {K F: Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {S T: Set (PrimeOf K)} {p: ℕ} [hp: Fact p.Prime]
    {ζ: K} {hz: IsPrimitiveRoot ζ p} [Finite S] [Finite T] [IsTotallyComplex K]

theorem Frame.correction (A: Frame hz S) (B: Frame hz T)
    (hs: Stable S) (hu: NoInertia S) (hst: S ⊆ T) (x: Kˣ) (he: profile S p x = 1)
    (hx: x ∈ extraUnits S T) (hc: TrivialOver F (B.symbol (profile T p x)))
    (bad: Finset ℕ) :
    ∃ z: Kˣ,profile T p z = profile T p x ∧ CyclicSupport S T p F bad z:=by
  by_cases hn: profile T p x = 1
  · exact ⟨1,by rw [map_one,hn],fun _ _ h => False.elim (h (ord_one _))⟩
  exact (show Data A B F x from ⟨hs,hu,hst,he,hx,hn,hc⟩).cyclic bad

omit [IsGalois K F] [Finite S] [Finite T] [IsTotallyComplex K] hp in
theorem CyclicSupport.units {bad: Finset ℕ} {z: Kˣ} (h: CyclicSupport S T p F bad z) :
    z ∈ extraUnits S T:=by
  intro v hv ho
  by_contra hn
  exact (h v ho hn).2.2.2 1 |>.1 (by simpa using hv)

end TameUnits

namespace PrimeLift
open CrossedMatrices NumberField
noncomputable abbrev baseGroup (K: FieldPart):=K.fixingSubgroup

theorem base_fixed {K: FieldPart} (g: baseGroup K) (x: K) :
    g.val x.val = x.val:=(K.mem_fixingSubgroup_iff _).mp g.property x.val x.property

namespace Layer
variable {p n: ℕ} [Fact p.Prime] {K: FieldPart} [NumberField K] {z: K}
    {P Q: Type} [Group P] [Group Q] (L: Layer p P Q)

noncomputable def relClass {N: Type} [Group N] [TopologicalSpace N] (u: N →* Q):=
  obstruction L.z (L.sec ∘ u)

end Layer
end PrimeLift

/- # Induction of a locally constant map from an open normal subgroup -/

namespace PrimeLift
variable {G H Q: Type} [Group G] [Group H] [Group Q] [TopologicalSpace G]

structure Section (N: Subgroup G) (r: G →* H) where
  ker: ∀ g: G,g ∈ N ↔ r g = 1
  lc: IsLocallyConstant r
  t: H → G
  one: t 1 = 1
  spec: ∀ h,r (t h) = h

namespace Section
variable {N: Subgroup G} {r: G →* H} (T: Section N r)

theorem exists_of_surj (hk: ∀ g,g ∈ N ↔ r g = 1)
    (hl: IsLocallyConstant r) (h: Function.Surjective r): Nonempty (Section N r):=by
  classical
  choose f hf using h
  exact ⟨hk,hl,fun a => if a = 1 then 1 else f a,by simp,
    fun a => by split <;> simp_all⟩

def delta (g: G) (h: H): N:=
  ⟨(T.t h)⁻¹ * g * T.t ((r g)⁻¹ * h),(T.ker _).mpr (by
    rw [map_mul,map_mul,map_inv,T.spec,T.spec]
    group)⟩

theorem delta_mul (a b: G) (h: H) :
    T.delta (a*b) h = T.delta a h * T.delta b ((r a)⁻¹ * h):=by
  apply Subtype.ext
  simp only [delta,Subgroup.coe_mul,map_mul,mul_inv_rev,mul_assoc]
  group

@[simp] theorem delta_one (h: H): T.delta 1 h = 1:=by
  apply Subtype.ext
  simp [delta]

theorem delta_mem (g: N) (h: H) :
    (T.delta g h).val = (T.t h)⁻¹ * g.val * T.t h:=by
  simp [delta,(T.ker _).mp g.property]

@[simp] theorem delta_at (g: N): T.delta g 1 = g:=by
  apply Subtype.ext
  rw [delta_mem,T.one,inv_one,one_mul,mul_one]

theorem delta_continuous [IsTopologicalGroup G] (h: H) :
    Continuous fun g: G => T.delta g h:=
  Continuous.subtype_mk ((continuous_const.mul continuous_id).mul
    (T.lc.comp (fun a => T.t (a⁻¹*h))).continuous) _

def shift (H Q: Type) [Group H] [Group Q]: H →* MulAut (H → Q) where
  toFun a:={
    toFun f h:=f (a⁻¹ * h)
    invFun f h:=f (a * h)
    left_inv f:=funext fun h => by simp
    right_inv f:=funext fun h => by simp
    map_mul' _ _:=rfl }
  map_one' :=MulEquiv.ext fun f => funext fun h => by simp
  map_mul' a b:=MulEquiv.ext fun f => funext fun h => by
    change f ((a*b)⁻¹*h) = f (b⁻¹*(a⁻¹*h))
    rw [mul_inv_rev,mul_assoc]

abbrev Wreath (H Q: Type) [Group H] [Group Q]:=
  SemidirectProduct (H → Q) H (shift H Q)

def induce (u: N →* Q): G →* Wreath H Q where
  toFun g:=⟨fun h => u (T.delta g h),r g⟩
  map_one' :=SemidirectProduct.ext (funext fun h => by
    change u (T.delta 1 h) = 1; rw [delta_one,map_one]) (map_one _)
  map_mul' a b:=SemidirectProduct.ext (funext fun h => by
    change u (T.delta (a*b) h) = u (T.delta a h) * u (T.delta b ((r a)⁻¹*h))
    rw [delta_mul,map_mul]) (map_mul _ _ _)

theorem induce_lc [IsTopologicalGroup G] [Finite H] (u: N →* Q)
    (hu: IsLocallyConstant u): IsLocallyConstant (T.induce u):=
  (locally_constant_pi (f:=fun g h => u (T.delta g h)) fun h =>
    hu.comp_continuous (T.delta_continuous h)).comp₂ T.lc SemidirectProduct.mk

theorem induce_left (u: N →* Q) (g: N): (T.induce u g).left 1 = u g:=by
  change u (T.delta g 1) = _
  rw [delta_at]

theorem induce_ker (u: N →* Q) (g: G): T.induce u g = 1 ↔
    g ∈ N ∧ ∀ h,u (T.delta g h) = 1:=by
  constructor
  · intro h
    exact ⟨(T.ker _).mpr (congrArg SemidirectProduct.right h),
      fun a => congrFun (congrArg SemidirectProduct.left h) a⟩
  · rintro ⟨hg,ht⟩
    exact SemidirectProduct.ext (funext ht) ((T.ker g).mp hg)

end Section


noncomputable def baseSection (K: FieldPart) [FiniteDimensional ℚ K] [Normal ℚ K] :
    Section (baseGroup K) (restrict K):=
  Classical.choice (Section.exists_of_surj (fun g => by
    rw [← MonoidHom.mem_ker,restrict,K.restrictNormalHom_ker])
    (lc_restrict K) (AlgEquiv.restrictNormalHom_surjective Omega))

end PrimeLift

/- # A finite Galois field for an induced homomorphism -/

namespace PrimeLift
open NumberField IntermediateField CrossedMatrices
variable {K E: FieldPart} [IsGalois ℚ K] [NumberField K]
    [IsGalois ℚ E] [NumberField E] {Q: Type} [Group Q]

instance Section.wreathFinite {H Q: Type} [Group H] [Group Q] [Finite H] [Finite Q] :
    Finite (Section.Wreath H Q):=
  Finite.of_equiv ((H → Q) × H) SemidirectProduct.equivProd.symm

noncomputable def induced (u: baseGroup K →* Q):=(baseSection K).induce u

theorem induced_lc (u: baseGroup K →* Q) (h: IsLocallyConstant u) :
    IsLocallyConstant (induced u):=(baseSection K).induce_lc u h

theorem induced_field [Finite Q] (u: baseGroup K →* Q) (hu: IsLocallyConstant u) :
    ∃ (E: FieldPart) (_: IsGalois ℚ E) (_: NumberField E)
      (ρ: Gal(E/ℚ) →* Section.Wreath Gal(K/ℚ) Q),
      K ≤ E ∧ Function.Injective ρ ∧ (∀ g,ρ (restrict E g) = induced u g) ∧
      Nat.card Gal(E/ℚ) ≤ Nat.card Q ^ Nat.card Gal(K/ℚ) * Nat.card Gal(K/ℚ):=by
  obtain ⟨E,hE,he,ρ,hρ,hf⟩:=field_for (induced u) (induced_lc u hu)
  let: NumberField E:=NumberField.of_module_finite ℚ E
  refine ⟨E,hE,inferInstance,ρ,?_,hρ,hf,?_⟩
  · intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,mem_fixedField_iff]
    intro g hg
    have h1: restrict E g = 1:=MonoidHom.mem_ker.mp (by rw [restrict,E.restrictNormalHom_ker]; exact hg)
    have ht: induced u g = 1:=(hf g).symm.trans (by rw [h1,map_one])
    exact (K.mem_fixingSubgroup_iff _).mp (((baseSection K).induce_ker _ _).mp ht).1 x hx
  · apply (Nat.card_le_card_of_injective ρ hρ).trans
    rw [SemidirectProduct.card,Nat.card_fun]

end PrimeLift

namespace PrimeLift
open NumberField IntermediateField CrossedMatrices

variable {K E: FieldPart} [IsGalois ℚ K] [NumberField K]
    {Q: Type} [Group Q]

def Off (K: FieldPart) (q: Nat.Primes): Prop:=∀ a,Inert q a → a ∈ baseGroup K

def CyclicSafe (u: baseGroup K →* Q) (q: Nat.Primes): Prop:=
  Off K q ∧ ((∀ a,Inert q a → induced u a = 1) ∨
    ∀ t: Absolute,∃ x: Q,∀ g: baseGroup K,∀ (a: Absolute) (n: ℕ),
      Inert q a → g.val = t⁻¹*(a*sigma q^n)*t → u g ∈ Subgroup.zpowers x)

end PrimeLift

/- # Kummer characters on the absolute group of the base field -/

namespace PrimeLift.Kummer
open TameRadicals TameUnits NumberField IntermediateField
variable {K: FieldPart} {m: ℕ} [NeZero m] {ζ: K} (hz: IsPrimitiveRoot ζ m)

def Radical (m: ℕ) (x: Kˣ) (y: Omega):=y^m = ((x: K): Omega)

theorem radical (x: Kˣ): ∃ y,Radical m x y:=
  IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero (NeZero.ne m))

theorem nonzero {x: Kˣ} {y: Omega} (h: Radical m x y): y ≠ 0:=by
  intro he
  apply x.ne_zero
  apply (algebraMap K Omega).injective
  change ((x: K): Omega) = _
  rw [← show y^m = _ from h,he,zero_pow (NeZero.ne m),map_zero]

omit [NeZero m] in
include hz in
theorem primitive: IsPrimitiveRoot ζ.val m:=
  hz.map_of_injective (algebraMap K Omega).injective

include hz in
theorem exists_character (x: Kˣ) :
    ∃ χ: baseGroup K →* Target m,IsLocallyConstant χ ∧
    ∀ (g: baseGroup K) (y: Omega),Radical m x y →
      g.val y = y * ζ.val ^ (χ g).toAdd.val:=by
  obtain ⟨y,hy⟩:=radical (m:=m) x
  have hy' :=nonzero hy
  have hp:=primitive hz
  have he (g: baseGroup K): (g.val y)^m = y^m:=by
    unfold Radical at hy
    rw [← map_pow,hy,base_fixed]
  choose a ha using fun g => root_exponent hp hy' (he g)
  have h1: a 1 = 0:=rotation_unique hp hy' (by rw [← ha,ZMod.val_zero,pow_zero,mul_one]; rfl)
  have hm (g h: baseGroup K): a (g*h) = a g + a h:=by
    apply rotation_unique hp hy'
    rw [← ha,rotation_add hp]
    change g.val (h.val y) = _
    rw [ha,map_mul,ha,map_pow,base_fixed,mul_assoc]
  let χ: baseGroup K →* Target m:=
    ⟨⟨fun g => Multiplicative.ofAdd (a g),congrArg Multiplicative.ofAdd h1⟩,
      fun g h => congrArg Multiplicative.ofAdd (hm g h)⟩
  refine ⟨χ,?_,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [((lc_omega y).comp_continuous
      (continuous_subtype_val (p:=(· ∈ baseGroup K)))).eventually_eq g] with h hh
    exact congrArg Multiplicative.ofAdd (rotation_unique hp hy'
      ((ha h).symm.trans (hh.trans (ha g))))
  · intro g w hw
    obtain ⟨i,hi⟩:=root_exponent hp hy' (show w^m = y^m from Eq.trans hw (Eq.symm hy))
    rw [hi,map_mul,ha,map_pow,base_fixed,mul_right_comm]
    rfl

noncomputable def character (hz: IsPrimitiveRoot ζ m) (x: Kˣ):=
  (exists_character hz x).choose

theorem lc (x: Kˣ): IsLocallyConstant (character hz x):=
  (exists_character hz x).choose_spec.1

theorem act (x: Kˣ) (g: baseGroup K) {y: Omega} (h: Radical m x y) :
    g.val y = y * ζ.val ^ (character hz x g).toAdd.val:=
  (exists_character hz x).choose_spec.2 g y h

theorem eq_one (x: Kˣ) (g: baseGroup K) {y: Omega} (h: Radical m x y) :
    character hz x g = 1 ↔ g.val y = y:=by
  rw [act hz x g h]
  constructor
  · intro e
    rw [e,toAdd_one,ZMod.val_zero,pow_zero,mul_one]
  · intro e
    apply Multiplicative.toAdd.injective
    exact rotation_unique (primitive hz) (nonzero h)
      (by rw [e,toAdd_one,ZMod.val_zero,pow_zero,mul_one])

noncomputable def map (hz: IsPrimitiveRoot ζ m): Kˣ →* (baseGroup K →* Target m) where
  toFun:=character hz
  map_one' :=MonoidHom.ext fun g => (eq_one hz 1 g (y:=1) (by simp [Radical])).mpr (map_one _)
  map_mul' x y:=by
    obtain ⟨a,ha⟩:=radical (m:=m) x
    obtain ⟨b,hb⟩:=radical (m:=m) y
    have hc: Radical m (x*y) (a*b):=by
      unfold Radical at *
      rw [mul_pow,ha,hb,Units.val_mul,IntermediateField.coe_mul]
    apply MonoidHom.ext
    intro g
    apply Multiplicative.toAdd.injective
    apply rotation_unique (primitive hz) (mul_ne_zero (nonzero ha) (nonzero hb))
    rw [← act hz _ g hc,map_mul,act hz x g ha,act hz y g hb,MonoidHom.mul_apply,
      toAdd_mul,rotation_add (primitive hz),mul_mul_mul_comm]

theorem trivial_iff (x: Kˣ) :
    map hz x = 1 ↔ ∃ y: Kˣ,y^m = x:=by
  constructor
  · intro h
    obtain ⟨y,hy⟩:=radical (m:=m) x
    have hmem: y ∈ K:=by
      rw [← InfiniteGalois.fixedField_fixingSubgroup K,mem_fixedField_iff]
      exact fun g hg => (eq_one hz x ⟨g,hg⟩ hy).mp (DFunLike.congr_fun h ⟨g,hg⟩)
    let a: K:=⟨y,hmem⟩
    have hn: a ≠ 0:=fun he => nonzero hy (congrArg Subtype.val he)
    exact ⟨Units.mk0 a hn,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact Subtype.ext hy)⟩
  · rintro ⟨y,rfl⟩
    apply MonoidHom.ext
    intro g
    refine (eq_one hz _ _ (y:=(y.val: Omega)) ?_).mpr (base_fixed g y.val)
    rw [Radical,Units.val_pow_eq_pow_val,IntermediateField.coe_pow]

theorem surj [NumberField K] (χ: baseGroup K →* Target m) (hχ: IsLocallyConstant χ) :
    ∃ x: Kˣ,map hz x = χ:=by
  have hp:=primitive hz
  let u (g: baseGroup K):=ζ.val ^ (-(χ g).toAdd).val
  have hm (g h: baseGroup K): u (g*h) = u g * g.val (u h):=by
    unfold u
    rw [map_mul,toAdd_mul,neg_add,rotation_add hp,map_pow,base_fixed]
  obtain ⟨y,hy,he⟩:=continuous_ninety (H:=baseGroup K) K.fixingSubgroup_isOpen u
    (hχ.comp fun a => ζ.val ^ (-a.toAdd).val)
    (fun g => pow_ne_zero _ (hp.ne_zero (NeZero.ne m))) hm
  have ha (g: baseGroup K): g.val y = y * ζ.val ^ (χ g).toAdd.val:=by
    calc
      _ = (ζ.val ^ ((χ g).toAdd + -(χ g).toAdd).val) * g.val y:=by simp
      _ = _:=by rw [rotation_add hp,mul_assoc,show ζ.val ^ (-(χ g).toAdd).val * g.val y = y from he g,mul_comm]
  have hmem: y^m ∈ K:=by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K,mem_fixedField_iff]
    intro g hg
    rw [map_pow,show g y = _ from ha ⟨g,hg⟩,mul_pow,pow_right_comm ζ.val,hp.pow_eq_one,one_pow,mul_one]
  let a: K:=⟨y^m,hmem⟩
  have hn: a ≠ 0:=fun he => pow_ne_zero m hy (congrArg Subtype.val he)
  let x:=Units.mk0 a hn
  refine ⟨x,MonoidHom.ext fun g => ?_⟩
  apply Multiplicative.toAdd.injective
  exact rotation_unique hp hy ((act hz x g (y:=y) rfl).symm.trans (ha g))

end PrimeLift.Kummer

/- # Prime ideals over a transported absolute residue map -/

namespace PrimeLift
open NumberField IntermediateField IsDedekindDomain TameUnits
variable {K: FieldPart} {L: Type} [Field L] [NumberField L] [Algebra L Omega]

noncomputable def moved (q: Nat.Primes) (t: Absolute): Integers →+* Residue q:=
  (residue q).comp (MulSemiringAction.toRingHom Absolute Integers t)

noncomputable def placeMap (L: Type) [Field L] [Algebra L Omega] (q: Nat.Primes)
    (t: Absolute): 𝓞 L →+* Residue q:=
  (moved q t).comp (algebraMap (𝓞 L) Integers)

noncomputable def above (L: Type) [Field L] [NumberField L] [Algebra L Omega]
    (q: Nat.Primes) (t: Absolute): PrimeOf L:=
  ⟨RingHom.ker (placeMap L q t),RingHom.ker_isPrime _,
    ker_residue_ne_bot _ q.val q.property.ne_zero⟩

theorem above_iff (q: Nat.Primes) (t: Absolute) (a: 𝓞 L) :
    a ∈ (above L q t).asIdeal ↔ placeMap L q t a = 0:=Iff.rfl

theorem place_map_action [Normal ℚ K] (q: Nat.Primes) (t: Absolute) (a: 𝓞 K) :
    placeMap K q t a = at_field K q (restrict K t • a):=(at_field_action K q t a).symm

theorem above_below [NumberField K] [Algebra K L] [IsScalarTower K L Omega]
    (q: Nat.Primes) (t: Absolute) :
    below K (above L q t) = above K q t:=by
  apply HeightOneSpectrum.ext
  ext a
  change placeMap L q t (algebraMap (𝓞 K) (𝓞 L) a) = 0 ↔ placeMap K q t a = 0
  simp only [placeMap,RingHom.comp_apply]
  have he: algebraMap (𝓞 L) Integers (algebraMap (𝓞 K) (𝓞 L) a) = inc K a:=
    RingOfIntegers.ext ((IsScalarTower.algebraMap_apply K L Omega a.val).symm)
  rw [he]

theorem inc_abstract (x: Integers)
    (hx: (x: Omega) ∈ (algebraMap L Omega).toRatAlgHom.fieldRange) :
    ∃ a: 𝓞 L,algebraMap (𝓞 L) Integers a = x:=by
  obtain ⟨a,ha⟩:=AlgHom.mem_fieldRange.mp hx
  change algebraMap L Omega a = (x: Omega) at ha
  have hi: IsIntegral ℤ a:=IsIntegral.tower_bot (algebraMap L Omega).injective
    (ha.symm ▸ x.property)
  exact ⟨⟨a,hi⟩,RingOfIntegers.ext ha⟩

theorem match_residue (L: Type) [Field L] [NumberField L] [Algebra L Omega]
    {k: Type} [Field k] (v w: Integers →+* k)
    (h: ∀ a: 𝓞 L,v (algebraMap (𝓞 L) Integers a) = w (algebraMap (𝓞 L) Integers a)) :
    ∃ b: Absolute,(∀ a: L,b (algebraMap L Omega a) = algebraMap L Omega a) ∧
      ∀ x,v (b • x) = w x:=by
  let E:=(algebraMap L Omega).toRatAlgHom.fieldRange
  let H:=E.fixingSubgroup
  let: CompactSpace H:=isCompact_iff_compactSpace.mp
    (InfiniteGalois.fixingSubgroup_isClosed E).isCompact
  have hc (x: Integers): IsLocallyConstant fun g: H => g • x:=
    (lc_integers x).comp_continuous continuous_subtype_val
  have he (x: Integers) (hx: ∀ g: H,g • x = x): v x = w x:=by
    have hx' : (x: Omega) ∈ E:=by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E,mem_fixedField_iff]
      exact fun g hg => congrArg RingOfIntegers.val (hx ⟨g,hg⟩)
    obtain ⟨a,rfl⟩:=inc_abstract (L:=L) x hx'
    exact h a
  obtain ⟨b,hb⟩:=point_transitive hc v w he
  exact ⟨b.val,fun a => (E.mem_fixingSubgroup_iff _).mp b.property _ ⟨a,rfl⟩,hb⟩

noncomputable def autK (g: baseGroup K): Gal(Omega/K) where
  __:=g.val.toRingEquiv
  commutes' :=base_fixed g

variable [Algebra K L] [IsScalarTower K L Omega] [IsGalois K L]

noncomputable def atLevel (L: Type) [Field L] [Algebra K L] [Algebra L Omega]
    [IsScalarTower K L Omega] [IsGalois K L] (g: baseGroup K): Gal(L/K):=
  (autK g).restrictNormal L

omit [NumberField L] in
theorem atLevel_apply (g: baseGroup K) (x: L) :
    algebraMap L Omega (atLevel L g x) = g.val (algebraMap L Omega x):=
  (autK g).restrictNormal_commutes L x

theorem atLevel_inc (g: baseGroup K) (a: 𝓞 L) :
    algebraMap (𝓞 L) Integers (atLevel L g • a) = g.val • algebraMap (𝓞 L) Integers a:=
  RingOfIntegers.ext (atLevel_apply g a.val)

omit [NumberField L] in
theorem atLevel_surjective: Function.Surjective (atLevel (K:=K) L):=by
  intro s
  obtain ⟨a,ha⟩:=AlgEquiv.restrictNormalHom_surjective Omega s
  refine ⟨⟨a.restrictScalars ℚ,?_⟩,ha⟩
  exact (K.mem_fixingSubgroup_iff _).mpr fun x hx => a.commutes (⟨x,hx⟩: K)

theorem lift_level {k: Type} [Field k] (v w: Integers →+* k)
    (s: Gal(L/K)) (h: ∀ x: 𝓞 L,v (algebraMap (𝓞 L) Integers (s • x)) =
      w (algebraMap (𝓞 L) Integers x)) :
    ∃ g: baseGroup K,atLevel L g = s ∧ ∀ x,v (g.val • x) = w x:=by
  obtain ⟨a,rfl⟩:=atLevel_surjective (L:=L) s
  let u:=v.comp (MulSemiringAction.toRingHom Absolute Integers a.val)
  obtain ⟨b,hb,he⟩:=match_residue L u w (by
    intro x
    have hx:=h x
    rw [atLevel_inc] at hx
    exact hx)
  have hk: b ∈ baseGroup K:=by
    apply (K.mem_fixingSubgroup_iff _).mpr
    intro x hx
    have hh:=hb (algebraMap K L (⟨x,hx⟩: K))
    rw [← IsScalarTower.algebraMap_apply] at hh
    exact hh
  let g:=a * (⟨b,hk⟩: baseGroup K)
  refine ⟨g,?_,fun x => by change v ((a.val*b) • x) = _; rw [mul_smul]; exact he x⟩
  ext x
  apply (algebraMap L Omega).injective
  rw [atLevel_apply,atLevel_apply]
  change a.val (b _) = _
  rw [hb]

end PrimeLift

/- # Absolute descriptions of the finite inertia and decomposition groups -/

namespace PrimeLift
open NumberField IntermediateField TameUnits
open scoped Pointwise
variable {K: FieldPart} {L: Type} [Field L] [NumberField L] [Algebra L Omega]
    [Algebra K L] [IsScalarTower K L Omega] [IsGalois K L]

theorem power_at (q: Nat.Primes) (t: Absolute) (s: Gal(L/K)) (n: ℕ) :
    (∀ x: 𝓞 L,placeMap L q t (s • x) = (placeMap L q t x) ^ (q.val^n)) ↔
      ∃ g: baseGroup K,atLevel L g = s ∧
        ∃ a,Inert q a ∧ g.val = t⁻¹ * (a * sigma q ^ n) * t:=by
  constructor
  · intro h
    obtain ⟨g,hg,he⟩:=lift_level (moved q t) (moved q (sigma q ^ n * t)) s (by
      intro x
      change placeMap L q t (s • x) = residue q ((sigma q ^ n * t) • _)
      rw [h,mul_smul,sigma_power]
      rfl)
    let a:=t*g.val*(sigma q ^ n * t)⁻¹
    refine ⟨g,hg,a,?_,by unfold a; group⟩
    intro x
    change residue q ((t*g.val*(sigma q ^ n * t)⁻¹) • x) = _
    rw [mul_smul,mul_smul]
    exact (he _).trans (congrArg (residue q) (smul_inv_smul (sigma q ^ n * t) x))
  · rintro ⟨g,rfl,a,ha,hg⟩ x
    change residue q (t • algebraMap (𝓞 L) Integers (atLevel L g • x)) =
      residue q (t • algebraMap (𝓞 L) Integers x) ^ _
    rw [atLevel_inc,hg,← mul_smul,← mul_assoc t _ t,mul_inv_cancel_left,mul_smul,mul_smul,ha,sigma_power]

theorem level_inertia (q: Nat.Primes) (t: Absolute) (s: Gal(L/K)) :
    s ∈ (above L q t).asIdeal.inertia Gal(L/K) ↔
      ∃ g: baseGroup K,atLevel L g = s ∧
        ∃ a,Inert q a ∧ g.val = t⁻¹ * a * t:=by
  have h: s ∈ (above L q t).asIdeal.inertia Gal(L/K) ↔
      ∀ x: 𝓞 L,placeMap L q t (s • x) = (placeMap L q t x) ^ (q.val^0):=by
    change (∀ x: 𝓞 L,s • x - x ∈ (above L q t).asIdeal) ↔ _
    simp only [above_iff,map_sub,sub_eq_zero,pow_zero,pow_one]
  rw [h,power_at]
  simp

theorem level_decomp (q: Nat.Primes) (t: Absolute) (s: Gal(L/K)) :
    s ∈ MulAction.stabilizer Gal(L/K) (above L q t).asIdeal ↔
      ∃ g: baseGroup K,atLevel L g = s ∧
        ∃ (a: Absolute) (n: ℕ),Inert q a ∧ g.val = t⁻¹ * (a * sigma q ^ n) * t:=by
  let v:=placeMap L q t
  let P:=(above L q t).asIdeal
  have hm: (RingHom.ker v).IsMaximal:=
    (RingHom.ker_isPrime _).isMaximal (ker_residue_ne_bot _ q.val q.property.ne_zero)
  constructor
  · intro hs
    obtain ⟨n,hn⟩:=residue_power v q.val (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) s) (by
      intro x hx
      change s • x ∈ P
      rw [← show s • P = P from hs,Ideal.smul_mem_pointwise_smul_iff]
      exact hx)
    obtain ⟨g,hg,a,ha,he⟩:=(power_at q t s n).mp hn
    exact ⟨g,hg,a,n,ha,he⟩
  · rintro ⟨g,hg,a,n,ha,he⟩
    have h:=(power_at q t s n).mpr ⟨g,hg,a,ha,he⟩
    rw [MulAction.mem_stabilizer_iff]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,above_iff,above_iff]
    have he' :=h (s⁻¹ • x)
    rw [smul_inv_smul] at he'
    rw [he',pow_eq_zero_iff (pow_ne_zero n q.property.ne_zero)]

end PrimeLift

/- # Inertia and decomposition tests for Kummer characters -/

namespace PrimeLift
open TameUnits NumberField IntermediateField IsDedekindDomain RamificationRank Polynomial
open scoped Pointwise

variable {K: FieldPart} {B: Type} [Group B]

def Silent (q: Nat.Primes) (t: Absolute) (u: baseGroup K →* B): Prop:=
  ∀ (g: baseGroup K) (a: Absolute),Inert q a → g.val = t⁻¹ * a * t → u g = 1

def KilledAt (q: Nat.Primes) (t: Absolute) (u: baseGroup K →* B): Prop:=
  ∀ (g: baseGroup K) (a: Absolute) (n: ℕ),Inert q a →
    g.val = t⁻¹ * (a * sigma q^n) * t → u g = 1

namespace Kummer
variable [NumberField K] {p: ℕ} [hp: Fact p.Prime] {ζ: K} (hz: IsPrimitiveRoot ζ p)
    {x: Kˣ} (hx: x ∉ (power Kˣ p).range)

include hz hx in
theorem radical_field :
    ∃ (L: Type) (_: Field L) (_: NumberField L) (_: Algebra K L) (_: IsGalois K L)
       (_: Algebra L Omega) (_: IsScalarTower K L Omega) (y: L),
      Module.finrank K L = p ∧ y^p = algebraMap K L (x: K):=by
  let f:=X^p - C (x: K)
  let L:=f.SplittingField
  have ht: (primitiveRoots p K).Nonempty:=⟨ζ,(mem_primitiveRoots hp.out.pos).mpr hz⟩
  have hf:=X_pow_sub_C_irreducible_of_prime hp.out (not_pow hx)
  let: IsGalois K L:=isGalois_of_isSplittingField_X_pow_sub_C ht hf L
  let: NumberField L:=NumberField.of_module_finite K L
  let j: L →ₐ[K] Omega:=IsAlgClosed.lift
  let: Algebra L Omega:=j.toRingHom.toAlgebra
  let: IsScalarTower K L Omega:=IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,_,
    finrank_of_isSplittingField_X_pow_sub_C ht hf L,rootOfSplitsXPowSubC_pow (n:=p) (x: K) L⟩

variable {L: Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Algebra L Omega] [IsScalarTower K L Omega] {y: L}
    (hy: y^p = algebraMap K L (x: K)) (he: Module.finrank K L = p)

omit [NumberField K] [NumberField L] in
include hy in
theorem eq_level (g: baseGroup K) :
    map hz x g = 1 ↔ atLevel L g y = y:=by
  have hr: Radical p x (algebraMap L Omega y):=by
    rw [Radical,← map_pow,hy,← IsScalarTower.algebraMap_apply]
    rfl
  rw [show map hz x g = character hz x g by rfl,eq_one hz _ _ hr,← atLevel_apply]
  exact (algebraMap L Omega).injective.eq_iff

omit [Algebra L Omega] [IsScalarTower K L Omega] in
include hx hy he in
theorem card_fixed (G: Subgroup Gal(L/K)) :
    (∀ s ∈ G,s y = y) ↔ Nat.card G = 1:=by
  constructor
  · intro h
    by_contra hn
    rw [prime_group he G hn] at h
    exact not_scalar hx hy ((IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun g => h g trivial)
  · intro h
    rw [Subgroup.card_eq_one.mp h]
    rintro g hg
    rw [Subgroup.mem_bot.mp hg]
    rfl

include hx hy he in
theorem silent_level (q: Nat.Primes) (t: Absolute) :
    Silent q t (map hz x) ↔ (above K q t).asIdeal.ramificationIdxIn (𝓞 L) = 1:=by
  rw [← inertia_card (above_below (L:=L) q t),← card_fixed hx hy he]
  constructor
  · intro h s hs
    obtain ⟨g,rfl,a,ha,hg⟩:=(level_inertia q t s).mp hs
    exact (eq_level hz hy g).mp (h g a ha hg)
  · intro h g a ha hg
    exact (eq_level hz hy g).mpr (h _ ((level_inertia q t _).mpr ⟨g,rfl,a,ha,hg⟩))

include hx hy he in
theorem killed_level (q: Nat.Primes) (t: Absolute) :
    KilledAt q t (map hz x) ↔ above K q t ∈ SunRelativeDensity.splitPrimes K L:=by
  have h1:=stabilizer_card (above_below (K:=K) (L:=L) q t)
  rw [show (above K q t ∈ SunRelativeDensity.splitPrimes K L) ↔
    Nat.card (MulAction.stabilizer Gal(L/K) (above L q t).asIdeal) = 1 by
      rw [h1]
      exact ⟨fun h => by rw [h.1,h.2,one_mul],fun h =>
        ⟨Nat.eq_one_of_dvd_one ⟨_,h.symm⟩,Nat.eq_one_of_dvd_one ⟨_,h.symm.trans (mul_comm _ _)⟩⟩⟩,← card_fixed hx hy he]
  constructor
  · intro h s hs
    obtain ⟨g,rfl,a,n,ha,hg⟩:=(level_decomp q t s).mp hs
    exact (eq_level hz hy g).mp (h g a n ha hg)
  · intro h g a n ha hg
    exact (eq_level hz hy g).mpr (h _ ((level_decomp q t _).mpr ⟨g,rfl,a,n,ha,hg⟩))

end Kummer
end PrimeLift

/- # Converting valuations and unit power tests to local Galois data -/

namespace PrimeLift.Kummer
open TameUnits NumberField IntermediateField IsDedekindDomain RamificationRank

variable {K: FieldPart} [NumberField K] {p: ℕ} [hp: Fact p.Prime] {ζ: K}
    (hz: IsPrimitiveRoot ζ p) {x: Kˣ} {q: Nat.Primes} {t: Absolute}

theorem trivial_of_power (h: x ∈ (power Kˣ p).range): map hz x = 1:=
  (trivial_iff hz x).mpr h

theorem killed_of_local (h: x ∈ localPowers (above K q t) p) :
    KilledAt q t (map hz x):=by
  by_cases hx: x ∈ (power Kˣ p).range
  · rw [trivial_of_power hz hx]
    exact fun _ _ _ _ _ => rfl
  obtain ⟨L,_,_,_,_,_,_,y,he,hy⟩:=radical_field hz hx
  exact (killed_level hz hx hy he q t).mpr (local_split hz hx hy he h)

theorem killed_iff (ht: (above K q t).valuation K (p: K) = 1)
    (ho: ord (above K q t) x = 0) :
    KilledAt q t (map hz x) ↔ x ∈ localPowers (above K q t) p:=by
  refine ⟨fun hc => ?_,killed_of_local hz⟩
  by_cases hx: x ∈ (power Kˣ p).range
  · exact (le_sup_left: (power Kˣ p).range ≤ localPowers _ p) hx
  obtain ⟨L,_,_,_,_,_,_,y,he,hy⟩:=radical_field hz hx
  exact split_local hy ho ht ((killed_level hz hx hy he q t).mp hc).2

theorem ord_of_silent (h: Silent q t (map hz x)) :
    (p: ℤ) ∣ ord (above K q t) x:=by
  by_cases hx: x ∈ (power Kˣ p).range
  · obtain ⟨z,rfl⟩:=hx
    change (p: ℤ) ∣ ord _ (z^p)
    rw [ord_pow]
    exact dvd_mul_right _ _
  obtain ⟨L,_,_,_,_,_,_,y,he,hy⟩:=radical_field hz hx
  have h1:=(silent_level hz hx hy he q t).mp h
  let w:=above L q t
  have hw: below K w = above K q t:=above_below q t
  let: w.asIdeal.LiesOver (above K q t).asIdeal:=over_of_eq _ _ hw
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)] at h1
  have hn: y ≠ 0:=by
    intro e
    rw [e,zero_pow hp.out.ne_zero] at hy
    exact x.ne_zero ((map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective).mp hy.symm)
  have hh: (Units.mk0 y hn)^p = up K L x:=Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hy)
  have ha:=ord_up w x
  rw [← hh,ord_pow,hw,h1,Nat.cast_one,one_mul] at ha
  exact ⟨_,ha.symm⟩

theorem silent_of_unit (ht: (above K q t).valuation K (p: K) = 1)
    (ho: ord (above K q t) x = 0): Silent q t (map hz x):=by
  by_cases hx: x ∈ (power Kˣ p).range
  · rw [trivial_of_power hz hx]
    exact fun _ _ _ _ => rfl
  obtain ⟨L,_,_,_,_,_,_,y,he,hy⟩:=radical_field hz hx
  exact (silent_level hz hx hy he q t).mpr
    (unit_unramified hz hy he (not_scalar hx hy) ((ord_zero_iff _ _).mp ho) ht)

theorem silent_iff (ht: (above K q t).valuation K (p: K) = 1) :
    Silent q t (map hz x) ↔ (p: ℤ) ∣ ord (above K q t) x:=by
  refine ⟨ord_of_silent hz,?_⟩
  rintro ⟨n,hn⟩
  obtain ⟨a,ha⟩:=uniformizer (above K q t)
  have h0: ord (above K q t) (x/(a^n)^p) = 0:=by
    rw [ord_div,ord_pow,ord_zpow,ha,mul_one,hn,sub_self]
  have h:=silent_of_unit hz ht h0
  rwa [map_div,(trivial_iff hz _).mpr ⟨_,rfl⟩,div_one] at h

end PrimeLift.Kummer

/- # Rational primes and their orbits in a finite normal field -/

namespace PrimeLift
open NumberField IntermediateField IsDedekindDomain TameUnits
open scoped Pointwise

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K]

instance galois_rat (K: FieldPart) [IsGalois ℚ K] :
    @IsGalois ℚ _ K _ DivisionRing.toRatAlgebra:=inferInstanceAs (IsGalois ℚ K)

theorem represent_prime (v: PrimeOf K) :
    ∃ (q: Nat.Primes) (t: Absolute),above K q t = v:=by
  obtain ⟨q,f,hf⟩:=CrossedMatrices.place_residue v
  obtain ⟨a,ha⟩:=residue_conjugate K q f
  obtain ⟨t,ht⟩:=(show Function.Surjective (restrict K) from
    AlgEquiv.restrictNormalHom_surjective Omega) a
  have he: placeMap K q t = f:=RingHom.ext fun x => by rw [place_map_action,ht,ha]
  exact ⟨q,t,HeightOneSpectrum.ext (show RingHom.ker (placeMap K q t) = _ by rw [he,hf])⟩

noncomputable def rational (v: PrimeOf K):=(represent_prime v).choose
noncomputable def transport (v: PrimeOf K):=(represent_prime v).choose_spec.choose

theorem represented (v: PrimeOf K): above K (rational v) (transport v) = v:=
  (represent_prime v).choose_spec.choose_spec

omit [IsGalois ℚ K] in
theorem above_nat (q: Nat.Primes) (t: Absolute) (n: ℕ) :
    (n: 𝓞 K) ∈ (above K q t).asIdeal ↔ q.val ∣ n:=by
  rw [above_iff,map_natCast,CharP.cast_eq_zero_iff _ q.val]

theorem rational_nat (v: PrimeOf K) (n: ℕ): (n: 𝓞 K) ∈ v.asIdeal ↔ (rational v).val ∣ n:=by
  conv => lhs; rw [← represented v]
  exact above_nat _ _ _

@[simp] theorem rational_above (q: Nat.Primes) (t: Absolute) :
    rational (above K q t) = q:=by
  apply Subtype.ext
  exact Nat.dvd_antisymm ((rational_nat _ q.val).mp ((above_nat _ _ _).mpr (dvd_refl _)))
    ((above_nat _ _ _).mp ((rational_nat _ _).mpr (dvd_refl _)))

theorem action_above (q: Nat.Primes) (s t: Absolute) :
    translate (restrict K s) (above K q t) = above K q (t*s⁻¹):=by
  apply HeightOneSpectrum.ext
  erw [← translate_ideal]
  ext a
  erw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,above_iff,above_iff,place_map_action,place_map_action]
  rw [map_mul,map_inv,mul_smul]
  rfl

theorem action_above_one (q: Nat.Primes) (t: Absolute) :
    above K q t = translate (restrict K t)⁻¹ (above K q 1):=by
  erw [← map_inv (restrict K) t]
  rw [action_above,inv_inv,one_mul]

theorem rational_translate (v: PrimeOf K) (s: Gal(K/ℚ)) :
    rational (translate s v) = rational v:=by
  obtain ⟨q,t,rfl⟩:=represent_prime v
  obtain ⟨a,rfl⟩:=(show Function.Surjective (restrict K) from
    AlgEquiv.restrictNormalHom_surjective Omega) s
  rw [action_above,rational_above,rational_above]

theorem orbit_iff (v w: PrimeOf K) :
    rational v = rational w ↔ ∃ s: Gal(K/ℚ),translate s v = w:=by
  constructor
  · intro h
    obtain ⟨q,t,rfl⟩:=represent_prime v
    obtain ⟨r,a,rfl⟩:=represent_prime w
    rw [rational_above,rational_above] at h
    subst r
    exact ⟨restrict K (a⁻¹*t),by rw [action_above,mul_inv_rev,inv_inv,mul_inv_cancel_left]⟩
  · rintro ⟨a,rfl⟩
    exact (rational_translate _ _).symm

end PrimeLift

/- # A finite exceptional set given by one rational cutoff -/

namespace PrimeLift
open NumberField IntermediateField IsDedekindDomain TameUnits RamificationRank

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K]

def sites (K: FieldPart) [NumberField K] [IsGalois ℚ K] (d: ℕ): Set (PrimeOf K):=
  {v | (rational v).val ≤ d}

theorem sites_stable (K: FieldPart) [NumberField K] [IsGalois ℚ K] (d: ℕ): Stable (sites K d):=by
  intro σ v hv
  change (rational (translate σ v)).val ≤ d
  erw [rational_translate v σ]
  exact hv

@[simp] theorem above_sites (q: Nat.Primes) (t: Absolute) (d: ℕ) :
    above K q t ∈ sites K d ↔ q.val ≤ d:=by
  change (rational _).val ≤ d ↔ _
  rw [rational_above]

theorem finite_above {R: Set Nat.Primes} (h: R.Finite) :
    {v: PrimeOf K | rational v ∈ R}.Finite:=by
  have ht:=(h.image fun q => above K q 1)
  let: Finite (↑((fun q => above K q 1) '' R)):=ht.to_subtype
  apply (saturation_finite ((fun q => above K q 1) '' R)).subset
  intro v hv
  obtain ⟨σ,hσ⟩:=(orbit_iff (above K (rational v) 1) v).mp (rational_above _ _)
  exact Set.mem_iUnion.mpr ⟨σ,_,⟨_,hv,rfl⟩,hσ⟩

instance sites_finite (K: FieldPart) [NumberField K] [IsGalois ℚ K] (d: ℕ) :
    Finite (sites K d):=by
  have h: {q: Nat.Primes | q.val ≤ d}.Finite:=
    (Set.finite_Iic d).preimage Subtype.val_injective.injOn
  exact (finite_above (K:=K) h).to_subtype

theorem contains_finite {S: Set (PrimeOf K)} (hs: S.Finite) :
    ∃ d: ℕ,S ⊆ sites K d:=by
  obtain ⟨d,hd⟩:=(hs.image fun v => (rational v).val).bddAbove
  exact ⟨d,fun v hv => hd ⟨v,hv,rfl⟩⟩

theorem sites_mono {d e: ℕ} (h: d ≤ e): sites K d ⊆ sites K e:=
  fun _ hv => Nat.le_trans hv h

theorem sites_rank {d: ℕ} (h: 3 ≤ d): 3 ≤ rank ((sites K d).unit K) + 1:=by
  classical
  let: Fintype (sites K d):=Fintype.ofFinite _
  let a: sites K d:=⟨above K ⟨2,Nat.prime_two⟩ 1,(above_sites _ _ _).mpr
    (show 2 ≤ d by omega)⟩
  let b: sites K d:=⟨above K ⟨3,Nat.prime_three⟩ 1,(above_sites _ _ _).mpr h⟩
  have hn: a ≠ b:=by
    intro he
    have hh:=congrArg (fun v: sites K d => rational v.val) he
    dsimp only [a,b] at hh
    erw [rational_above (K:=K) (⟨2,Nat.prime_two⟩: Nat.Primes) 1,
      rational_above (K:=K) (⟨3,Nat.prime_three⟩: Nat.Primes) 1] at hh
    exact (by decide: (2: ℕ) ≠ 3) (congrArg Subtype.val hh)
  let: Nontrivial (sites K d):=⟨a,b,hn⟩
  have hc:=Fintype.one_lt_card (α:=sites K d)
  rw [rank_units]
  omega

structure Setup (K: FieldPart) [NumberField K] [IsGalois ℚ K] (p d: ℕ): Prop where
  size: Nat.card Gal(K/ℚ) ≤ d
  prime: p ≤ d
  three: 3 ≤ d
  principal: PrincipalOutside (sites K d)
  wild: Wild p ⊆ sites K d
  unram: NoInertia (sites K d)

theorem setup (K: FieldPart) [IsGalois ℚ K] [NumberField K] (p: ℕ) [Fact p.Prime] :
    ∃ d,Setup K p d:=by
  obtain ⟨S,hS,hs⟩:=principal_outside K
  obtain ⟨e,he⟩:=contains_finite ((hS.union (wild_finite p K)).union
    (CrossedMatrices.finite_ramified K))
  let d:=e + 3 + p + Nat.card Gal(K/ℚ)
  have hu:=he.trans (sites_mono (show e ≤ d by unfold d; omega))
  refine ⟨d,by unfold d; omega,by unfold d; omega,by unfold d; omega,
    hs.mono (fun _ h => hu (Or.inl (Or.inl h))),fun _ h => hu (Or.inl (Or.inr h)),?_⟩
  intro v hv
  have h: CrossedMatrices.Unramified v:=by_contra fun hn => hv (hu (Or.inr hn))
  exact fun g hg => h g hg

namespace Setup
variable {p d: ℕ} [Fact p.Prime] (B: Setup K p d)

include B in
noncomputable def frame [IsTotallyComplex K] {ζ: K} (hz: IsPrimitiveRoot ζ p) :
    Frame hz (sites K d):=
  let hp:=power_pairing hz B.principal B.wild (sites_rank B.three)
  ⟨B.principal,B.wild,sites_rank B.three,hp.choose,hp.choose_spec⟩

end Setup
end PrimeLift

/- # Characterizing rational splitting by the Frobenius element -/

namespace PrimeLift
open NumberField IntermediateField IsDedekindDomain TameUnits
open scoped Pointwise

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} {q: Nat.Primes}

def SplitAt (K: FieldPart) (q: Nat.Primes): Prop:=sigma q ∈ baseGroup K

theorem base_iff (K: FieldPart) [IsGalois ℚ K] (g: Absolute) :
    g ∈ baseGroup K ↔ restrict K g = 1:=by
  rw [← MonoidHom.mem_ker,restrict,K.restrictNormalHom_ker]

theorem Setup.off (B: Setup K p d) (hq: d < q.val): Off K q:=by
  intro g hg
  apply (base_iff _ _).mpr
  have hv: above K q 1 ∉ sites K d:=by rw [above_sites]; omega
  apply B.unram _ hv
  intro a
  change restrict K g • a - a ∈ (above K q 1).asIdeal
  erw [above_iff,map_sub,sub_eq_zero,place_map_action,place_map_action,map_one,one_smul,one_smul]
  rw [at_field_action]
  exact hg _

theorem Setup.tame (B: Setup K p d) (hq: d < q.val) (t: Absolute) :
    (above K q t).valuation K (p: K) = 1:=by
  by_contra h
  have hv:=B.wild (show above K q t ∈ Wild p from h)
  rw [above_sites] at hv
  exact hq.not_ge hv

theorem frob_stabilizes (K: FieldPart) [NumberField K] [IsGalois ℚ K] (q: Nat.Primes) :
    translate (restrict K (sigma q))⁻¹ (above K q 1) = above K q 1:=by
  rw [← action_above_one]
  apply HeightOneSpectrum.ext
  ext x
  rw [above_iff,above_iff]
  change residue q (sigma q • inc K x) = 0 ↔ residue q ((1: Absolute) • inc K x) = 0
  rw [one_smul,sigma_frob,pow_eq_zero_iff q.property.ne_zero]

theorem free_conjugate {L: Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (a b: Gal(L/ℚ)) (v: PrimeOf L) (hb: translate b v = v)
    (h: ∀ s: Gal(L/ℚ),translate s (translate a v) = translate a v → s = 1) :
    b = 1:=by
  have hm:=h (a*b*a⁻¹) (by rw [translate_mul,translate_inv,translate_mul,hb])
  calc b = a⁻¹*(a*b*a⁻¹)*a:=by group
       _ = 1:=by rw [hm]; group

theorem free_split {t: Absolute}
    (h: ∀ s: Gal(K/ℚ),translate s (above K q t) = above K q t → s = 1) :
    SplitAt K q:=by
  rw [action_above_one q t] at h
  exact (base_iff _ _).mpr (inv_eq_one.mp
    (free_conjugate (restrict K t)⁻¹ _ _ (frob_stabilizes K q) h))

theorem SplitAt.free (hs: SplitAt K q) (ho: Off K q) {a: Gal(K/ℚ)}
    (ha: translate a (above K q 1) = above K q 1): a = 1:=by
  have h: a • (above K q 1).asIdeal = (above K q 1).asIdeal:=
    (translate_ideal a _).trans (congrArg HeightOneSpectrum.asIdeal ha)
  obtain ⟨g,n,hg,rfl⟩:=decomposition K q a (by
    intro x hx
    have hw: ∀ y: 𝓞 K,y ∈ (above K q 1).asIdeal ↔ at_field K q y = 0:=by
      intro y
      rw [above_iff,place_map_action,map_one,one_smul]
    rw [← hw,← h,Ideal.smul_mem_pointwise_smul_iff,hw]
    exact hx)
  exact (base_iff _ _).mp ((baseGroup K).mul_mem (ho _ hg) ((baseGroup K).pow_mem hs _))

theorem SplitAt.orbit (hs: SplitAt K q) (ho: Off K q) (a b: Absolute) :
    above K q a = above K q b ↔ restrict K a = restrict K b:=by
  rw [action_above_one q a,action_above_one q b]
  constructor
  · intro h
    have he:=hs.free ho (a:=restrict K b * (restrict K a)⁻¹) (by
      erw [translate_mul,h,← translate_mul,mul_inv_cancel,translate_one])
    exact (mul_inv_eq_one.mp he).symm
  · intro h
    rw [h]

end PrimeLift

/- # One inertia generator works simultaneously in every finite p-image -/

namespace PrimeLift
open TameUnits NumberField IntermediateField

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {q: Nat.Primes}

theorem induced_power {Q: Type} [Group Q] (f: baseGroup K →* Q) {a b: baseGroup K}
    {n: ℤ} (h: induced f a ^ n = induced f b): f a ^ n = f b:=by
  rw [← map_zpow] at h
  rw [← map_zpow]
  exact ((baseSection K).induce_left f (a^n)).symm.trans
    ((congrArg (fun m => m.left 1) h).trans ((baseSection K).induce_left f b))

theorem relative_cyclic (B: Setup K p d) (hq: d < q.val)
    {Q: Type} [Group Q] [Finite Q] (hQ: IsPGroup p Q)
    (u: baseGroup K →* Q) (hu: IsLocallyConstant u) :
    ∃ g: baseGroup K,Inert q g.val ∧
      ∀ a: baseGroup K,Inert q a.val → ∃ i: ℤ,u g ^ i = u a:=by
  have hn: ¬ q.val ∣ Nat.card (Section.Wreath Gal(K/ℚ) Q):=by
    obtain ⟨k,hk⟩:=IsPGroup.iff_card.mp hQ
    rw [SemidirectProduct.card,Nat.card_fun,hk,← pow_mul]
    intro h
    rcases q.property.dvd_mul.mp h with h|h
    · exact hq.not_ge ((Nat.le_of_dvd hp.out.pos (q.property.dvd_of_dvd_pow h)).trans B.prime)
    · exact hq.not_ge ((Nat.le_of_dvd Nat.card_pos h).trans B.size)
  obtain ⟨g,hg,he⟩:=(absolute_cyclic (induced u) (induced_lc u hu) q hn).1
  refine ⟨⟨g,B.off hq g hg⟩,hg,fun a ha => ?_⟩
  obtain ⟨n,hn⟩:=he _ ha
  exact ⟨n,induced_power u hn⟩

structure TameGenerator (K: FieldPart) (p: ℕ) (q: Nat.Primes) where
  g: baseGroup K
  inert: Inert q g.val
  generates: ∀ {Q: Type} [Group Q] [Finite Q],IsPGroup p Q →
    ∀ u: baseGroup K →* Q,IsLocallyConstant u →
      ∀ a: baseGroup K,Inert q a.val → u a ∈ Subgroup.zpowers (u g)

theorem generator_of_char (B: Setup K p d) (hq: d < q.val)
    (χ: baseGroup K →* Target p) (hχ: IsLocallyConstant χ) (g: baseGroup K)
    (hg: Inert q g.val) (hne: χ g ≠ 1): Nonempty (TameGenerator K p q):=by
  refine ⟨g,hg,?_⟩
  intro Q _ _ hQ u hu a ha
  have hP: IsPGroup p (Q × Target p):=by
    obtain ⟨n,hn⟩:=IsPGroup.iff_card.mp hQ
    exact IsPGroup.of_card (n:=n+1) (by rw [Nat.card_prod,hn,cycle_card,pow_succ])
  obtain ⟨b,_,hb⟩:=relative_cyclic B hq hP (u.prod χ) (hu.comp₂ hχ Prod.mk)
  obtain ⟨i,hi⟩:=hb _ hg
  have h1: χ b ^ i = χ g:=
    (map_zpow (MonoidHom.snd Q (Cycle p)) _ _).symm.trans (congrArg Prod.snd hi)
  have hc: ¬ (p: ℤ) ∣ i:=by
    rintro ⟨c,rfl⟩
    apply hne
    have hh: (χ b)^p = 1:=by
      have hh: χ b ^ Nat.card (Cycle p) = 1:=pow_card_eq_one'
      rwa [cycle_card] at hh
    rw [← h1,zpow_mul,zpow_natCast,hh,one_zpow]
  have hm: u b ^ i = u g:=
    (map_zpow (MonoidHom.fst Q (Cycle p)) _ _).symm.trans (congrArg Prod.fst hi)
  have ht:=p_root_mem hQ (Subgroup.zpowers (u g)) hc
    (hm.symm ▸ Subgroup.mem_zpowers (u g): u b ^ i ∈ Subgroup.zpowers (u g))
  obtain ⟨j,hj⟩:=hb a ha
  have hh: u b ^ j = u a:=
    (map_zpow (MonoidHom.fst Q (Cycle p)) _ _).symm.trans (congrArg Prod.fst hj)
  rw [← hh]
  exact (Subgroup.zpowers _).zpow_mem ht _

theorem generator_exists (B: Setup K p d) {ζ: K} (hz: IsPrimitiveRoot ζ p) (hq: d < q.val) :
    Nonempty (TameGenerator K p q):=by
  obtain ⟨x,hx⟩:=uniformizer (above K q 1)
  have hn: ¬ Silent q 1 (Kummer.map hz x):=by
    intro h
    have hdv:=Kummer.ord_of_silent hz h
    rw [hx] at hdv
    exact hp.out.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast hdv))
  unfold Silent at hn
  push Not at hn
  obtain ⟨g,a,ha,he,hg⟩:=hn
  rw [inv_one,one_mul,mul_one] at he
  exact generator_of_char B hq (Kummer.map hz x) (Kummer.lc hz x) g (he.symm ▸ ha) hg

end PrimeLift

/- # Fixed data for the relative lifting induction -/

namespace PrimeLift
open TameUnits NumberField IntermediateField

abbrev Outside (d: ℕ):={q: Nat.Primes // d < q.val}

structure Ground (K: FieldPart) [NumberField K] [IsGalois ℚ K] (p d: ℕ) extends Setup K p d where
  ζ: K
  primitive: IsPrimitiveRoot ζ p
  gen: ∀ s: Outside d,TameGenerator K p s.val

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [Fact p.Prime]
    {Q: Type} [Group Q] {q: Nat.Primes}

theorem ground {ζ: K} (hz: IsPrimitiveRoot ζ p): ∃ d,Nonempty (Ground K p d):=by
  obtain ⟨d,B⟩:=setup K p
  exact ⟨d,⟨B,ζ,hz,fun s => Classical.choice (generator_exists B hz s.property)⟩⟩

noncomputable def conjugateN (t: Absolute): baseGroup K →* baseGroup K where
  toFun g:=⟨t⁻¹*g.val*t,(base_iff _ _).mpr (by
    rw [map_mul,map_mul,map_inv,(base_iff K _).mp g.property,mul_one,inv_mul_cancel])⟩
  map_one' :=Subtype.ext (by simp)
  map_mul' a b:=Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem conjugateN_apply (t: Absolute) (g: baseGroup K) :
    (conjugateN t g).val = t⁻¹ * g.val * t:=rfl

@[simp] theorem conjugateN_one (g: baseGroup K): conjugateN 1 g = g:=
  Subtype.ext (by rw [conjugateN_apply,inv_one,one_mul,mul_one])

@[simp] theorem conjugateN_mul (a b: Absolute) (g: baseGroup K) :
    conjugateN (a*b) g = conjugateN b (conjugateN a g):=
  Subtype.ext (by simp only [conjugateN_apply,mul_inv_rev,mul_assoc])

theorem conjugateN_mem (t g: baseGroup K) :
    conjugateN t.val g = t⁻¹*g*t:=rfl

theorem conjugateN_cont (t: Absolute): Continuous (conjugateN (K:=K) t):=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

noncomputable def SplitAt.frob (h: SplitAt K q): baseGroup K:=⟨sigma q,h⟩

theorem circle_p: IsPGroup p (Target p):=
  IsPGroup.of_card (n:=1) (by rw [cycle_card,pow_one])

namespace Ground
variable (B: Ground K p d)

noncomputable abbrev τ (s: Outside d): baseGroup K:=(B.gen s).g

theorem inertia_at (s: Outside d): Inert s.val (B.τ s).val:=(B.gen s).inert

theorem silent_gen [Finite Q] (hQ: IsPGroup p Q) {u: baseGroup K →* Q}
    (hu: IsLocallyConstant u) (s: Outside d) (t: Absolute) :
    Silent s.val t u ↔ u (conjugateN t (B.τ s)) = 1:=by
  constructor
  · exact fun h => h _ _ (B.inertia_at s) rfl
  · intro h g a ha he
    let b: baseGroup K:=⟨a,B.off s.property _ ha⟩
    have hb: g = conjugateN t b:=Subtype.ext he
    obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp
      ((B.gen s).generates hQ (u.comp (conjugateN t))
        (hu.comp_continuous (conjugateN_cont t)) b ha)
    change u (conjugateN t (B.τ s)) ^ n = u (conjugateN t b) at hn
    rw [hb,← hn,h,one_zpow]

theorem killed_gen [Finite Q] (hQ: IsPGroup p Q) {u: baseGroup K →* Q}
    (hu: IsLocallyConstant u) (s: Outside d) (t: Absolute) (hs: SplitAt K s.val) :
    KilledAt s.val t u ↔ u (conjugateN t (B.τ s)) = 1 ∧ u (conjugateN t hs.frob) = 1:=by
  constructor
  · intro h
    exact ⟨h _ _ 0 (B.inertia_at s) (by rw [pow_zero,mul_one]; rfl),
      h _ 1 1 ((inertia s.val).one_mem) (by rw [pow_one,one_mul]; rfl)⟩
  · rintro ⟨h1,h2⟩ g a n ha hg
    let b: baseGroup K:=⟨a,B.off s.property _ ha⟩
    have hb:=(B.silent_gen hQ hu s t).mpr h1 (conjugateN t b) a ha rfl
    have he: g = conjugateN t (b * hs.frob ^ n):=Subtype.ext hg
    rw [he,map_mul,map_pow,map_mul,map_pow,hb,h2,one_pow,one_mul]

theorem ord_iff (s: Outside d) (t: Absolute) (x: Kˣ) :
    Kummer.map B.primitive x (conjugateN t (B.τ s)) = 1 ↔
      (p: ℤ) ∣ ord (above K s.val t) x:=
  (B.silent_gen circle_p (Kummer.lc B.primitive x) s t).symm.trans
    (Kummer.silent_iff B.primitive (B.tame s.property t))

theorem frob_iff (s: Outside d) (t: Absolute) (hs: SplitAt K s.val)
    {x: Kˣ} (hx: ord (above K s.val t) x = 0) :
    Kummer.map B.primitive x (conjugateN t hs.frob) = 1 ↔
      x ∈ localPowers (above K s.val t) p:=by
  have he:=(B.killed_gen circle_p (Kummer.lc B.primitive x) s t hs).symm.trans
    (Kummer.killed_iff B.primitive (B.tame s.property t) hx)
  have hn:=(B.ord_iff s t x).mpr (by rw [hx]; exact dvd_zero _)
  exact (and_iff_right hn).symm.trans he

end Ground
end PrimeLift

/- # A fixed finite test set for characters unramified outside the cutoff -/

namespace PrimeLift.Ground
open TameUnits NumberField IntermediateField RamificationRank

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
  (B: Ground K p d)

theorem unramified_unit {χ: baseGroup K →* Target p} (hχ: IsLocallyConstant χ)
    (h: ∀ s: Outside d,∀ t: Absolute,χ (conjugateN t (B.τ s)) = 1) :
    ∃ x: (sites K d).unit K,Kummer.map B.primitive x.val = χ:=by
  obtain ⟨x,rfl⟩:=Kummer.surj B.primitive χ hχ
  have hv (v: PrimeOf K) (ho: v ∉ sites K d): (p: ℤ) ∣ ord v x:=by
    obtain ⟨q,t,rfl⟩:=represent_prime v
    have hq:=lt_of_not_ge (mt (above_sites q t d).mpr ho)
    exact (B.ord_iff ⟨q,hq⟩ t x).mp (h _ _)
  obtain ⟨z,hz,_⟩:=clear_orders (T:=Set.univ) B.principal (x:=x)
    (fun v _ ho => hv v ho)
  exact ⟨⟨_,ord_criterion.mpr fun v ho => hz v trivial ho⟩,by
    change Kummer.map B.primitive (x/z^p) = _
    rw [map_div,(Kummer.trivial_iff B.primitive _).mpr ⟨_,rfl⟩,div_one]⟩

theorem detect :
    ∃ D: Set (baseGroup K),D.Finite ∧ ∀ χ: baseGroup K →* Target p,
      IsLocallyConstant χ → (∀ s: Outside d,∀ t: Absolute,χ (conjugateN t (B.τ s)) = 1) →
      (∀ g ∈ D,χ g = 1) → χ = 1:=by
  classical
  let A:=(sites K d).unit K
  let f:=(Kummer.map B.primitive).comp A.subtype
  let: Finite (Classes p A):=finite_units
  let φ: A ⧸ (power A p).range →* (baseGroup K →* Target p):=
    QuotientGroup.lift _ f (by
      rintro _ ⟨a,rfl⟩
      change Kummer.map B.primitive (a.val^p) = 1
      exact (Kummer.trivial_iff B.primitive _).mpr ⟨a.val,rfl⟩)
  let: Finite (A ⧸ (power A p).range):=Finite.of_equiv (Classes p A) Additive.ofMul.symm
  have he (a: A ⧸ (power A p).range): ∃ g,φ a g = 1 → φ a = 1:=by
    by_cases h: φ a = 1
    · exact ⟨1,fun _ => h⟩
    · by_contra! hh
      exact h (MonoidHom.ext fun g => (hh g).1)
  choose probe hp' using he
  refine ⟨Set.range probe,Set.finite_range _,fun χ hc hr h => ?_⟩
  obtain ⟨x,rfl⟩:=B.unramified_unit hc hr
  let a: A ⧸ (power A p).range:=(x: A)
  exact hp' a (h _ ⟨a,rfl⟩)

end PrimeLift.Ground

/- # The two nonzero scalars converting local Kummer coordinates -/

namespace PrimeLift.Ground
open TameUnits NumberField IntermediateField RamificationRank
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    (B: Ground K p d)

theorem ord_formula (s: Outside d) (t: Absolute) :
    ∃ c: ZMod p,c ≠ 0 ∧ ∀ x: Kˣ,
      (Kummer.map B.primitive x (conjugateN t (B.τ s))).toAdd =
        c * (ord (above K s.val t) x: ZMod p):=by
  let v:=above K s.val t
  obtain ⟨a,ha⟩:=uniformizer v
  let χ:=Kummer.map B.primitive
  let g:=conjugateN t (B.τ s)
  refine ⟨(χ a g).toAdd,?_,fun x => ?_⟩
  · intro h
    have he:=(B.ord_iff s t a).mp (Multiplicative.toAdd.injective h)
    rw [ha] at he
    exact hp.out.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast he))
  · have he:=(B.ord_iff s t (x/a^(ord v x))).mpr (by
      rw [ord_div,ord_zpow,ha,mul_one,sub_self]; exact dvd_zero _)
    rw [map_div,map_zpow,MonoidHom.div_apply,MonoidHom.zpow_apply,div_eq_one] at he
    rw [he,toAdd_zpow,zsmul_eq_mul,mul_comm]

theorem frob_formula (s: Outside d) (t: Absolute) (hs: SplitAt K s.val) :
    ∃ c: ZMod p,c ≠ 0 ∧ ∀ x: Kˣ,ord (above K s.val t) x = 0 →
      (Kummer.map B.primitive x (conjugateN t hs.frob)).toAdd =
        c * (residueLog B.primitive (above K s.val t) x).toAdd:=by
  let v:=above K s.val t
  let g:=conjugateN t hs.frob
  let χ:=Kummer.map B.primitive
  let l:=residueLog B.primitive v
  obtain ⟨a,ha,ha'⟩:=realize_log B.primitive (B.tame s.property t) 1
  refine ⟨(χ a g).toAdd,?_,fun x hx => ?_⟩
  · intro h
    have he:=(B.frob_iff s t hs ha).mp (Multiplicative.toAdd.injective h)
    exact one_ne_zero (α:=ZMod p) (ha'.symm.trans
      (congrArg Multiplicative.toAdd ((log_iff B.primitive (B.tame s.property t) ha).mpr he)))
  · let n:=(l x).toAdd.val
    have h0: ord v (x/a^n) = 0:=by rw [ord_div,ord_pow,ha,hx,mul_zero,sub_zero]
    have h1: l (x/a^n) = 1:=by
      apply Multiplicative.toAdd.injective
      rw [map_div,map_pow,toAdd_div,toAdd_pow,nsmul_eq_mul,show (l a).toAdd = 1 from ha',
        mul_one,show (n: ZMod p) = _ from ZMod.natCast_zmod_val (l x).toAdd,sub_self,toAdd_one]
    have he:=(B.frob_iff s t hs h0).mpr ((log_iff B.primitive (B.tame s.property t) h0).mp h1)
    rw [map_div,map_pow,MonoidHom.div_apply,MonoidHom.pow_apply,div_eq_one] at he
    rw [he,toAdd_pow,nsmul_eq_mul,show (n: ZMod p) = _ from ZMod.natCast_zmod_val (l x).toAdd,
      mul_comm]

end PrimeLift.Ground

/- # Realizing all finite inertia prescriptions at split places -/

namespace PrimeLift
open TameUnits NumberField IntermediateField RamificationRank
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]

theorem same_transport {A: Type} [CommGroup A] (u: baseGroup K →* A)
    (g: baseGroup K) {t b: Absolute} (h: restrict K t = restrict K b) :
    u (conjugateN t g) = u (conjugateN b g):=by
  let c: baseGroup K:=⟨t⁻¹*b,(base_iff _ _).mpr (by rw [map_mul,map_inv,h,inv_mul_cancel])⟩
  have he: b = t*c.val:=(mul_inv_cancel_left t b).symm
  rw [he,conjugateN_mul,conjugateN_mem,map_mul,map_mul,map_inv,mul_comm (u c)⁻¹,
    mul_assoc,inv_mul_cancel,mul_one]

namespace Ground
variable (B: Ground K p d)

theorem set_order (s: Outside d) (t: Absolute) (y: Target p) :
    ∃ n: ℤ,(y = 1 → n = 0) ∧ ∀ x: Kˣ,ord (above K s.val t) x = n →
      Kummer.map B.primitive x (conjugateN t (B.τ s)) = y:=by
  obtain ⟨c,hc,h⟩:=B.ord_formula s t
  refine ⟨(y.toAdd / c).val,fun hy => by simp [hy],fun x hx => ?_⟩
  apply Multiplicative.toAdd.injective
  rw [h,hx,Int.cast_natCast,ZMod.natCast_zmod_val,mul_div_cancel₀ _ hc]

end Ground
end PrimeLift

/- # Auxiliary extensions corresponding to equivariant kernels -/

namespace PrimeLift
open TameUnits NumberField IntermediateField

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {Q: Type} [Group Q]

def InvariantKer (u: baseGroup K →* Q): Prop:=
  ∀ (t: Absolute) (g: baseGroup K),u g = 1 → u (conjugateN t g) = 1

theorem InvariantKer.iff {u: baseGroup K →* Q} (h: InvariantKer u) (t: Absolute)
    (g: baseGroup K): u (conjugateN t g) = 1 ↔ u g = 1:=by
  refine ⟨fun e => ?_,h t g⟩
  have he:=h t⁻¹ _ e
  rwa [← conjugateN_mul,mul_inv_cancel,conjugateN_one] at he

def Models (u: baseGroup K →* Q) (L: Type) [Field L] [Algebra K L]
    [Algebra L Omega] [IsScalarTower K L Omega] [IsGalois K L]: Prop:=
  ∀ g: baseGroup K,atLevel L g = 1 ↔ u g = 1

theorem model_field [Finite Q] {u: baseGroup K →* Q} (hu: IsLocallyConstant u)
    (hi: InvariantKer u) :
    ∃ (L: Type) (_: Field L) (_: NumberField L) (_: Algebra K L) (_: IsGalois K L)
      (_: Algebra L Omega) (_: IsScalarTower K L Omega),Models u L:=by
  obtain ⟨F,hF,hf,ρ,i,hρ,he,_⟩:=induced_field u hu
  let: Algebra K F:=(inclusion i).toRingHom.toAlgebra
  let: IsScalarTower ℚ K F:=IsScalarTower.of_algebraMap_eq fun x => ((inclusion i).commutes x).symm
  let: IsScalarTower K F Omega:=IsScalarTower.of_algebraMap_eq fun _ => rfl
  let: IsGalois K F:=IsGalois.tower_top_of_isGalois ℚ K F
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  intro g
  have hk: atLevel F g = 1 ↔ restrict F g.val = 1:=by
    have h (x: F): atLevel F g x = restrict F g.val x:=
      Subtype.ext ((atLevel_apply g x).trans (AlgEquiv.restrictNormalHom_apply F g.val x).symm)
    exact ⟨fun H => AlgEquiv.ext fun x => (h x).symm.trans (DFunLike.congr_fun H x),
      fun H => AlgEquiv.ext fun x => (h x).trans (DFunLike.congr_fun H x)⟩
  rw [hk,← hρ.eq_iff,he,map_one]
  constructor
  · intro h
    exact ((baseSection K).induce_left u g).symm.trans
      (congrArg (fun a => a.left 1) h)
  · intro h
    refine ((baseSection K).induce_ker u _).mpr ⟨g.property,fun a => ?_⟩
    have ht: (baseSection K).delta g a = conjugateN ((baseSection K).t a) g:=
      Subtype.ext ((baseSection K).delta_mem g a)
    rw [ht]
    exact hi _ _ h

variable {u: baseGroup K →* Q} {L: Type} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [Algebra L Omega] [IsScalarTower K L Omega]

theorem Models.kills (M: Models u L) {q: Nat.Primes} {t: Absolute}
    (h: above K q t ∈ SunRelativeDensity.splitPrimes K L): KilledAt q t u:=by
  intro g a n ha hg
  apply (M g).mp
  exact no_stabilizer (above_below (L:=L) q t) h
    ((level_decomp q t _).mpr ⟨g,rfl,a,n,ha,hg⟩)

theorem Models.factor (M: Models u L) {p: ℕ} [Fact p.Prime] {ζ: K}
    (hz: IsPrimitiveRoot ζ p) {x: Kˣ} {y: L} (hy: y^p = algebraMap K L (x: K)) :
    u.ker ≤ (Kummer.map hz x).ker:=by
  intro g hg
  apply (Kummer.eq_level hz hy _).mpr
  rw [(M g).mpr hg]
  rfl

end PrimeLift

/- # Fresh degree-one primes split in the auxiliary field -/

namespace PrimeLift
open TameUnits NumberField IntermediateField

section
variable {K L: Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {v: PrimeOf K}

theorem prime_degree_split (hu: v ∉ SunRelativeDensity.ramified K L)
    {w: PrimeOf L} (hw: below K w = v) (hp: w.asIdeal.absNorm.Prime) :
    v ∈ SunRelativeDensity.splitPrimes K L:=by
  let: w.asIdeal.LiesOver v.asIdeal:=over_of_eq _ _ hw
  refine ⟨SunRelativeDensity.unramified K L v hu,?_⟩
  have h:=SunPrimeIdeal.prime_norm_gt_one K v
  apply pow_right_injective₀ (Nat.zero_lt_of_lt h) h.ne'
  dsimp only
  rw [pow_one,Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(L/K),
    Ideal.absNorm_pow_inertiaDeg]
  exact (norm_eq_under_prime (K:=K) hp).symm.trans (congrArg (fun a => a.asIdeal.absNorm) hw)

theorem split_away (L: Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (T: Set (PrimeOf K)) [Finite T] :
    ∃ v: PrimeOf K,v ∉ T ∧ v.asIdeal.absNorm.Prime ∧ v ∈ SunRelativeDensity.splitPrimes K L:=by
  classical
  let hr:=(Set.toFinite T).union (SunRelativeDensity.ramified_finite K L)
  let bad:=hr.toFinset.image fun v => v.asIdeal.absNorm
  obtain ⟨w,hw,hb,_⟩:=fixed_prime (1: Gal(L/L)) bad
  let a:=below L w
  let v:=below K a
  have hn: v ∉ T ∪ SunRelativeDensity.ramified K L:=fun h => hb
    (Finset.mem_image.mpr ⟨v,hr.mem_toFinset.mpr h,norm_eq_under_prime (K:=K) hw⟩)
  exact ⟨v,fun h => hn (Or.inl h),by rw [show v.asIdeal.absNorm = _ from norm_eq_under_prime (K:=K) hw]; exact hw,
    prime_degree_split (fun h => hn (Or.inr h)) (w:=a) rfl hw⟩

theorem fresh_splits [IsGalois ℚ K] {bad: Finset ℕ} (h: Fresh L bad v) :
    v ∈ SunRelativeDensity.splitPrimes K L:=by
  obtain ⟨w,hw,hp⟩:=h.above
  exact prime_degree_split (by simpa using h.good 1) hw hp

end

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} {q: Nat.Primes}
    {Q: Type} [Group Q] {u: baseGroup K →* Q}
    {L: Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Algebra L Omega] [IsScalarTower K L Omega]

theorem Models.kills_all (M: Models u L) (hi: InvariantKer u) {a: Absolute}
    (h: above K q a ∈ SunRelativeDensity.splitPrimes K L)
    (ho: Off K q) (hs: SplitAt K q) (t: Absolute): KilledAt q t u:=by
  intro g b n hb hg
  let c: baseGroup K:=⟨b*sigma q^n,(baseGroup K).mul_mem (ho _ hb) ((baseGroup K).pow_mem hs n)⟩
  have hc:=M.kills h (conjugateN a c) b n hb rfl
  rw [show g = conjugateN t c from Subtype.ext hg]
  exact hi t _ ((hi.iff a c).mp hc)

theorem Setup.split_prime (B: Setup K p d) {t: Absolute} (hq: d < q.val)
    (h: (above K q t).asIdeal.absNorm.Prime): SplitAt K q:=by
  refine free_split (t:=t) fun s hs => B.unram _ ?_ _ (degree_one_inertia h ?_)
  · rw [above_sites]
    exact hq.not_ge
  · exact (translate_ideal s _).trans (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hs)

theorem Models.dummy (M: Models u L) (hi: InvariantKer u) (B: Setup K p d)
    (e: ℕ) (he: d ≤ e) :
    ∃ q: Nat.Primes,e < q.val ∧ SplitAt K q ∧ ∀ t,KilledAt q t u:=by
  obtain ⟨v,hv,hp,hs⟩:=split_away L (sites K e)
  obtain ⟨q,t,rfl⟩:=represent_prime v
  have hq:=lt_of_not_ge (mt (above_sites _ _ _).mpr hv)
  have hq' :=lt_of_le_of_lt he hq
  have hl:=B.split_prime hq' hp
  exact ⟨q,hq,hl,M.kills_all hi hs (B.off hq') hl⟩

end PrimeLift

/- # Selecting rational split primes at which to prescribe Frobenius -/

namespace PrimeLift
open NumberField IntermediateField TameUnits

structure Selection (K: FieldPart) (d e: ℕ) (I: Type) where
  le: d ≤ e
  pick: I → Outside d
  inj: Function.Injective pick
  bound: ∀ i,(pick i).val.val ≤ e
  split: ∀ i,SplitAt K (pick i).val

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d e k: ℕ} [hp: Fact p.Prime]
    {I: Type} [Fintype I] (B: Ground K p d) (M: Selection K d e I)

namespace Selection

noncomputable def v (i: I):=above K (M.pick i).val 1

theorem out (i: I): M.v i ∉ sites K d:=
  mt (above_sites _ _ _).mp (M.pick i).property.not_ge

theorem mem (h: e ≤ k) (i: I): M.v i ∈ sites K k:=
  (above_sites _ _ _).mpr ((M.bound i).trans h)

theorem same_prime {s: Outside d} {t: Absolute} {i: I}
    (h: above K s.val t = M.v i): s = M.pick i:=by
  apply Subtype.ext
  exact (rational_above s.val t).symm.trans
    ((congrArg rational h).trans (rational_above _ _))

theorem v_inj: Function.Injective M.v:=
  fun i j h => M.inj (M.same_prime (s:=M.pick i) (t:=1) (i:=j) h)

include B in
theorem same_iff (s: Outside d) (t: Absolute) (i: I) :
    above K s.val t = M.v i ↔ s = M.pick i ∧ restrict K t = 1:=by
  have he (h: s = M.pick i): above K s.val t = M.v i ↔ restrict K t = 1:=by
    subst s
    rw [v,(M.split i).orbit (B.off (M.pick i).property),map_one]
  exact ⟨fun h => ⟨M.same_prime h,(he (M.same_prime h)).mp h⟩,fun h => (he h.1).mpr h.2⟩

noncomputable def data (k: ℕ) (x: I → Kˣ): Profiles (sites K k) p:=
  ∏ i,slot (sites K k) p (M.v i) (x i)

theorem data_apply (x: I → Kˣ) (v: sites K k) :
    M.data (p:=p) k x v = ∏ i,slot (sites K k) p (M.v i) (x i) v:=by
  let f: Profiles (sites K k) p →* LocalClass v.val p:=
    { toFun:=fun y => y v
      map_one' :=rfl
      map_mul' _ _:=rfl }
  exact map_prod f (fun i => slot (sites K k) p (M.v i) (x i)) Finset.univ

theorem data_at (h: e ≤ k) (x: I → Kˣ) (i: I) :
    M.data (p:=p) k x ⟨M.v i,M.mem h i⟩ = (x i: LocalClass (M.v i) p):=by
  classical
  rw [M.data_apply,Finset.prod_eq_single i]
  · exact slot_at _ _
  · intro j _ hj
    exact slot_other (x j) (u:=⟨M.v i,M.mem h i⟩) (fun he => hj (M.v_inj he.symm))
  · simp

theorem data_off (x: I → Kˣ) (v: sites K k) (h: ∀ i,v.val ≠ M.v i) :
    M.data (p:=p) k x v = 1:=by
  rw [M.data_apply]
  exact Finset.prod_eq_one fun i _ => slot_other (x i) (u:=v) (h i)

theorem profile_data {x: I → Kˣ} {z: Kˣ} (h: e ≤ k)
    (he: profile (sites K k) p z = M.data k x) (i: I) :
    z/x i ∈ localPowers (M.v i) p:=
  QuotientGroup.eq_iff_div_mem.mp ((congrFun he ⟨M.v i,M.mem h i⟩).trans (M.data_at (p:=p) h x i))

theorem profile_off {x: I → Kˣ} {z: Kˣ}
    (he: profile (sites K k) p z = M.data k x) {v: PrimeOf K} (hv: v ∈ sites K k)
    (h: ∀ i,v ≠ M.v i): z ∈ localPowers v p:=
  QuotientGroup.eq_one_iff _ |>.mp ((congrFun he ⟨v,hv⟩).trans (M.data_off _ _ h))

end Selection

end PrimeLift

/- # Writing the reciprocity test as a weighted sum over the selected primes -/

namespace PrimeLift.Selection
open TameUnits NumberField IntermediateField
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d e: ℕ} [hp: Fact p.Prime]
    {I: Type} [Fintype I] (M: Selection K d e I) (B: Ground K p d)

def Values (x: I → Kˣ) (f: I → ZMod p): Prop:=
  ∀ i,ord (M.v i) (x i) = 0 ∧ (Kummer.map B.primitive (x i) (M.split i).frob).toAdd = f i

theorem values (f: I → ZMod p): ∃ x: I → Kˣ,M.Values B x f:=by
  suffices ∀ i,∃ x: Kˣ,ord (M.v i) x = 0 ∧
      (Kummer.map B.primitive x (M.split i).frob).toAdd = f i by
    exact Classical.axiomOfChoice this
  intro i
  obtain ⟨a,ha,h⟩:=B.frob_formula (M.pick i) 1 (M.split i)
  obtain ⟨x,hx,he⟩:=realize_log B.primitive (B.tame (M.pick i).property 1) (f i/a)
  have he' :=h x hx
  rw [conjugateN_one,he,mul_div_cancel₀ _ ha] at he'
  exact ⟨x,hx,he'⟩

def Weights (A: Frame B.primitive (sites K e)) (w: I → ZMod p): Prop:=
  ∀ (f: I → ZMod p) (x: I → Kˣ),M.Values B x f → ∀ a: (sites K e).unit K,
    A.symbol (M.data e x) (cls p a) =
      ∑ i,w i * f i * (Kummer.map B.primitive a.val (B.τ (M.pick i))).toAdd

theorem symbol_prod {L: Type} [Field L] [NumberField L] {ζ: L}
    {hz: IsPrimitiveRoot ζ p} {S: Set (PrimeOf L)}
    (C: Frame hz S) (x: I → Profiles S p) (a: S.unit L) :
    C.symbol (∏ i,x i) (cls p a) = ∑ i,C.symbol (x i) (cls p a):=by
  classical
  let s: Profiles S p →* Target p:={
    toFun y:=Multiplicative.ofAdd (C.symbol y (cls p a))
    map_one' :=by rw [C.symbol_one]; rfl
    map_mul' y z:=by rw [C.symbol_add]; rfl }
  exact (congrArg Multiplicative.toAdd (map_prod s x Finset.univ)).trans
    (toAdd_prod _ _)

theorem weights [IsTotallyComplex K] (A: Frame B.primitive (sites K e)) :
    ∃ w: I → ZMod p,(∀ i,w i ≠ 0) ∧ M.Weights B A w:=by
  choose a ha ho using fun i => B.ord_formula (M.pick i) 1
  choose b hb hf using fun i => B.frob_formula (M.pick i) 1 (M.split i)
  choose c hc hl using fun i =>
    (B.frame B.primitive).slot_rule A (sites_mono M.le) (M.mem (le_refl e) i) (M.out i)
  refine ⟨fun i => c i / (b i * a i),fun i => div_ne_zero (hc i) (mul_ne_zero (hb i) (ha i)),?_⟩
  intro f x hx y
  rw [data,symbol_prod]
  apply Finset.sum_congr rfl
  intro i _
  have h1:=ho i y.val
  have h2:=hf i (x i) (hx i).1
  rw [conjugateN_one] at h1 h2
  rw [hl i _ (hx i).1,h1,← (hx i).2,h2]
  unfold v
  have h3:=ha i
  have h4:=hb i
  field_simp

end PrimeLift.Selection

/- # Realizing the same Frobenius prescription beyond a larger cutoff -/

namespace PrimeLift.Selection
open NumberField IntermediateField TameUnits
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d e k: ℕ} [hp: Fact p.Prime]
    {I: Type} [Fintype I] (M: Selection K d e I) {B: Ground K p d}

theorem restrict_data {x: I → Kˣ} {z: Kˣ} (h: e ≤ k)
    (he: profile (sites K k) p z = M.data k x) :
    profile (sites K e) p z = M.data e x:=by
  classical
  funext v
  by_cases hv: ∃ i,v.val = M.v i
  · obtain ⟨i,hi⟩:=hv
    have he' : v = ⟨M.v i,M.mem le_rfl i⟩:=Subtype.ext hi
    rw [he',M.data_at le_rfl]
    exact QuotientGroup.eq_iff_div_mem.mpr (M.profile_data h he i)
  · rw [M.data_off (p:=p) x v (not_exists.mp hv)]
    exact (QuotientGroup.eq_one_iff _).mpr (M.profile_off he
      (sites_mono h v.property) (not_exists.mp hv))

theorem data_one {x: I → Kˣ} {z: Kˣ} (h: e ≤ k)
    (he: profile (sites K k) p z = M.data k x) :
    profile (sites K d) p z = 1:=by
  apply (profile_zero _ _ _).mpr
  intro v hv
  exact M.profile_off he (sites_mono (M.le.trans h) hv)
    (fun i hi => M.out i (hi ▸ hv))

theorem data_unit (A: Frame B.primitive (sites K k)) {x: I → Kˣ}
    {f: I → ZMod p} (h: e ≤ k) (hx: M.Values B x f) :
    ∃ z: Kˣ,profile (sites K k) p z = M.data k x ∧ z ∈ extraUnits (sites K d) (sites K k):=by
  classical
  obtain ⟨y,hy⟩:=A.represent (M.data k x)
  have hd (v: PrimeOf K) (hv: v ∈ sites K k) (_: v ∉ sites K d) :
      (p: ℤ) ∣ ord v y:=by
    by_cases ht: ∃ i,v = M.v i
    · obtain ⟨i,rfl⟩:=ht
      have ha:=local_ord (M.profile_data h hy i)
      rwa [ord_div,(hx i).1,sub_zero] at ha
    · exact local_ord (M.profile_off hy hv (not_exists.mp ht))
  obtain ⟨a,ha,_⟩:=clear_orders B.principal hd
  exact ⟨_,(profile_div_power _ _ _).trans hy,ha⟩

variable {Q: Type} [Group Q]

def Allows (B: Ground K p d) (w f: I → ZMod p) (u: baseGroup K →* Q): Prop:=
  ∀ χ: baseGroup K →* Target p,IsLocallyConstant χ → u.ker ≤ χ.ker →
    (∀ s: Outside d,e < s.val.val → ∀ t: Absolute,χ (conjugateN t (B.τ s)) = 1) ∧
    (∑ i,w i * f i * (χ (B.τ (M.pick i))).toAdd) = 0

theorem allows_field {L: Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Algebra L Omega] [IsScalarTower K L Omega] {u: baseGroup K →* Q}
    (model: Models u L) (h: e ≤ k) (A: Frame B.primitive (sites K e))
    (C: Frame B.primitive (sites K k)) {z: Kˣ} {x: I → Kˣ} {w f: I → ZMod p}
    (hw: M.Weights B A w) (hx: M.Values B x f) (he: profile (sites K k) p z = M.data k x)
    (hz: z ∈ extraUnits (sites K d) (sites K k)) (hc: M.Allows B w f u) :
    TrivialOver L (C.symbol (profile (sites K k) p z)):=by
  intro y a ha
  obtain ⟨hr,hs⟩:=hc (Kummer.map B.primitive y.val)
    (Kummer.lc B.primitive _) (model.factor B.primitive ha)
  have hd (v: PrimeOf K) (_: v ∈ sites K k) (ho: v ∉ sites K e) :
      (p: ℤ) ∣ ord v y.val:=by
    obtain ⟨q,t,rfl⟩:=represent_prime v
    have he' :=lt_of_not_ge (mt (above_sites q t e).mpr ho)
    let s: Outside d:=⟨q,lt_of_le_of_lt M.le he'⟩
    exact (B.ord_iff s t _).mp (hr s he' t)
  obtain ⟨b,c,hbc⟩:=unit_clear A.hs (sites_mono h) (x:=y) hd
  have hχ: Kummer.map B.primitive y.val = Kummer.map B.primitive b.val:=by
    rw [hbc]
    change Kummer.map B.primitive (b.val*c.val^p) = _
    rw [map_mul,(Kummer.trivial_iff _ _).mpr ⟨_,rfl⟩,mul_one]
  rw [hχ] at hs
  have h0: A.value z b = 0:=by
    rw [Frame.value,M.restrict_data h he,hw f x hx b,hs]
  obtain ⟨d',hd',hv⟩:=A.compatible C (sites_mono h)
  have h1:=hv z (fun v hk' he' => hz v hk' (fun h0 => he' (sites_mono M.le h0))) b
  rw [h0,eq_comm,mul_eq_zero] at h1
  have h2: cls p (c^p) = 0:=(cls_eq_zero p _).mpr ⟨c,rfl⟩
  rw [hbc,cls_mul,h2,add_zero]
  exact h1.resolve_left hd'

end PrimeLift.Selection

/- # New ramification at one member of a split orbit -/

namespace PrimeLift.Ground
open NumberField IntermediateField TameUnits
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d k: ℕ} [hp: Fact p.Prime]
    {Q: Type} [Group Q] (B: Ground K p d)

def Quiet (u: baseGroup K →* Q) (s: Outside d): Prop:=
  ∀ t: Absolute,u (conjugateN t (B.τ s)) = 1

def Pulse (u: baseGroup K →* Q) (χ: baseGroup K →* Target p) (s: Outside d): Prop:=
  SplitAt K s.val ∧ (∀ t,KilledAt s.val t u) ∧
    ∃ t: Absolute,χ (conjugateN t (B.τ s)) ≠ 1 ∧
      ∀ b: Absolute,restrict K b ≠ restrict K t → KilledAt s.val b χ

theorem pulse_of_support {L: Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Algebra L Omega] [IsScalarTower K L Omega] {u: baseGroup K →* Q}
    (model: Models u L) (hi: InvariantKer u) {z: Kˣ} {bad: Finset ℕ}
    (h: CyclicSupport (sites K d) (sites K k) p L bad z)
    (s: Outside d) (hn: ¬ B.Quiet (Kummer.map B.primitive z) s) :
    k < s.val.val ∧ B.Pulse u (Kummer.map B.primitive z) s:=by
  unfold Quiet at hn
  obtain ⟨t,ht⟩:=not_forall.mp hn
  let v:=above K s.val t
  have hv: v ∉ sites K d:=mt (above_sites _ _ _).mp s.property.not_ge
  have he: ord v z ≠ 0:=fun e => ht ((B.ord_iff s t z).mpr (by rw [e]; exact dvd_zero _))
  obtain ⟨fr,_,_,hc⟩:=h v hv he
  have hs:=B.split_prime s.property fr.degree
  have hk: v ∉ sites K k:=by simpa using (hc 1).1
  refine ⟨lt_of_not_ge (mt (above_sites _ _ _).mpr hk),hs,
    model.kills_all hi (fresh_splits fr) (B.off s.property) hs,t,ht,fun b hb => ?_⟩
  obtain ⟨σ,hσ⟩:=(orbit_iff v (above K s.val b)).mp
    ((rational_above _ _).trans (rational_above _ _).symm)
  have hn: σ ≠ 1:=by
    rintro rfl
    exact hb ((hs.orbit (B.off s.property) b t).mp (hσ.symm.trans (translate_one v)))
  apply Kummer.killed_of_local
  rw [← hσ]
  exact (hc σ).2 hn

theorem new_ramification [IsTotallyComplex K] {L: Type} [Field L] [NumberField L] [Algebra K L]
    {z: Kˣ} {bad: Finset ℕ} (h: CyclicSupport (sites K d) (sites K k) p L bad z)
    (he: profile (sites K d) p z = 1) (hn: Kummer.map B.primitive z ≠ 1) :
    ∃ s: Outside d,¬ B.Quiet (Kummer.map B.primitive z) s:=by
  by_contra! hc
  have hz: z ∈ (sites K d).unit K:=by
    apply ord_criterion.mpr
    intro v hv
    by_contra ho
    obtain ⟨_,h1,h2,_⟩:=h v hv ho
    obtain ⟨q,t,rfl⟩:=represent_prime v
    let s: Outside d:=⟨q,lt_of_not_ge (mt (above_sites q t d).mpr hv)⟩
    have hdv:=(B.ord_iff s t z).mp (hc s t)
    exact h2.not_ge (Int.le_of_dvd h1 hdv)
  have hw: (⟨z,hz⟩: (sites K d).unit K) ∈ (unitProfile (sites K d) p).ker:=he
  rw [unit_kernel B.primitive B.principal B.wild] at hw
  obtain ⟨a,ha⟩:=hw
  exact hn ((Kummer.trivial_iff _ _).mpr ⟨a.val,congrArg Subtype.val ha⟩)

end PrimeLift.Ground

/- # Arithmetic correction at a finite list of Frobenius elements -/

namespace PrimeLift.Selection
open NumberField IntermediateField TameUnits
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d e k: ℕ} [hp: Fact p.Prime]
    {I: Type} [Fintype I] (M: Selection K d e I) (B: Ground K p d)
    {Q: Type} [Group Q]

structure Adjustment (u: baseGroup K →* Q) (k: ℕ) (f: I → ZMod p)
    (χ: baseGroup K →* Target p): Prop where
  lc: IsLocallyConstant χ
  prescribed: ∀ i,(χ (M.split i).frob).toAdd = f i
  off: ∀ s: Outside d,s.val.val ≤ k → ∀ t,(∀ i,s = M.pick i → restrict K t ≠ 1) →
    KilledAt s.val t χ
  new: ∀ s: Outside d,¬ B.Quiet χ s → k < s.val.val ∧ B.Pulse u χ s
  active: (∃ i,f i ≠ 0) → ∃ s: Outside d,¬ B.Quiet χ s

theorem Adjustment.quiet {M: Selection K d e I} {B: Ground K p d}
    {u: baseGroup K →* Q} {f: I → ZMod p} {χ: baseGroup K →* Target p}
    (h: M.Adjustment B u k f χ) {s: Outside d} (hs: s.val.val ≤ k): B.Quiet χ s:=
  by_contra fun hn => hs.not_gt (h.new s hn).1

theorem old_value {x: I → Kˣ} {z: Kˣ} {f: I → ZMod p}
    (h: e ≤ k) (hx: M.Values B x f) (he: profile (sites K k) p z = M.data k x)
    (i: I): (Kummer.map B.primitive z (M.split i).frob).toAdd = f i:=by
  have h0:=Kummer.killed_of_local B.primitive (q:=(M.pick i).val) (t:=1)
    (M.profile_data h he i)
  have h1:=((B.killed_gen circle_p (u:=Kummer.map B.primitive (z/x i)) (Kummer.lc B.primitive (z/x i))
    (M.pick i) 1 (M.split i)).mp h0).2
  rw [conjugateN_one,map_div,MonoidHom.div_apply,div_eq_one] at h1
  rw [h1,(hx i).2]

theorem off_value {x: I → Kˣ} {z: Kˣ}
    (he: profile (sites K k) p z = M.data k x)
    (s: Outside d) (hs: s.val.val ≤ k) (t: Absolute)
    (h: ∀ i,s = M.pick i → restrict K t ≠ 1) :
    KilledAt s.val t (Kummer.map B.primitive z):=by
  apply Kummer.killed_of_local
  apply M.profile_off he ((above_sites _ _ _).mpr hs)
  intro i hi
  obtain ⟨h1,h2⟩:=(M.same_iff B s t i).mp hi
  exact h i h1 h2

theorem adjustment [IsTotallyComplex K] [Finite Q]
    {u: baseGroup K →* Q} (hu: IsLocallyConstant u) (hi: InvariantKer u)
    (h: e ≤ k) (A: Frame B.primitive (sites K e)) {w f: I → ZMod p}
    (hw: M.Weights B A w) (hc: M.Allows B w f u) :
    ∃ χ,M.Adjustment B u k f χ:=by
  obtain ⟨L,_,_,_,_,_,_,model⟩:=model_field hu hi
  obtain ⟨x,hx⟩:=M.values B f
  obtain ⟨C⟩:=A.extend (sites_mono h)
  obtain ⟨a,ha,ha'⟩:=M.data_unit C h hx
  have he:=M.data_one h ha
  have ht:=M.allows_field model h A C hw hx ha ha' hc
  obtain ⟨z,hz,hs⟩:=(B.frame B.primitive).correction C
    (sites_stable K d) B.unram (sites_mono (M.le.trans h)) a he ha' ht ∅
  have hv:=M.old_value B h hx (hz.trans ha)
  refine ⟨Kummer.map B.primitive z,Kummer.lc B.primitive z,hv,M.off_value B (hz.trans ha),
    B.pulse_of_support model hi hs,?_⟩
  rintro ⟨i,hn⟩
  refine B.new_ramification hs (M.data_one h (hz.trans ha)) ?_
  intro hh
  apply hn
  rw [← hv i,hh]
  rfl

end PrimeLift.Selection

/- # A Kummer character with a fresh free orbit of inertia values -/

namespace PrimeLift
open NumberField IntermediateField TameUnits

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d e: ℕ} [hp: Fact p.Prime]
    {Q: Type} [Group Q] {u: baseGroup K →* Q} (B: Ground K p d)

theorem Ground.bound (hu: IsLocallyConstant u) (hi: InvariantKer u) :
    ∃ k: ℕ,d ≤ k ∧ ∀ s: Outside d,k < s.val.val → B.Quiet u s:=by
  let f:=induced u
  obtain ⟨k,hk⟩:=((finite_ramification f (induced_lc u hu)).image
    (fun q: Nat.Primes => q.val)).bddAbove
  refine ⟨k+d,Nat.le_add_left _ _,fun s hs t => hi _ _ ?_⟩
  by_contra hn
  have h1: f (B.τ s).val ≠ f 1:=by
    rw [map_one]
    intro h
    exact hn (((baseSection K).induce_left u (B.τ s)).symm.trans (congrArg (fun a => a.left 1) h))
  exact hs.not_ge ((hk ⟨s.val,⟨_,B.inertia_at s,h1⟩,rfl⟩).trans (Nat.le_add_right k d))

namespace Ground

theorem fresh_character [IsTotallyComplex K] [Finite Q] (hu: IsLocallyConstant u)
    (hi: InvariantKer u) (he: d ≤ e) (hquiet: ∀ s: Outside d,e < s.val.val → B.Quiet u s) :
    ∃ χ: baseGroup K →* Target p,IsLocallyConstant χ ∧
      (∀ s: Outside d,s.val.val ≤ e → ∀ t,KilledAt s.val t χ) ∧
      (∀ s: Outside d,¬ B.Quiet χ s → e < s.val.val ∧ B.Pulse u χ s) ∧
      ∃ s: Outside d,¬ B.Quiet χ s:=by
  obtain ⟨L,_,_,_,_,_,_,model⟩:=model_field hu hi
  obtain ⟨q,hq,hs,hk⟩:=model.dummy hi B.toSetup e he
  let r: Outside d:=⟨q,lt_of_le_of_lt he hq⟩
  let M: Selection K d q.val Unit:=
    ⟨r.property.le,fun _ => r,fun _ _ _ => Subsingleton.elim _ _,fun _ => le_rfl,fun _ => hs⟩
  obtain ⟨A⟩:=(B.frame B.primitive).extend (sites_mono M.le)
  obtain ⟨w,_,hw⟩:=M.weights B A
  have hc: M.Allows B w (fun _ => 1) u:=by
    intro χ _ hχ
    constructor
    · exact fun s h t => hχ (hquiet s (hq.trans h) t)
    · have h0: u (B.τ r) = 1:=hk 1 _ _ 0 (B.inertia_at r) (by simp)
      have h1: χ (B.τ r) = 1:=hχ h0
      exact Finset.sum_eq_zero fun i _ => by
        change w i * 1 * (χ (B.τ r)).toAdd = 0
        rw [h1,toAdd_one,mul_zero]
  obtain ⟨χ,hχ⟩:=M.adjustment B hu hi le_rfl A hw hc
  refine ⟨χ,hχ.lc,fun s h t => hχ.off s (h.trans hq.le) t ?_,fun s h =>
    ⟨hq.trans (hχ.new s h).1,(hχ.new s h).2⟩,hχ.active ⟨(),one_ne_zero⟩⟩
  rintro i rfl
  exact (hq.not_ge h).elim

end Ground
end PrimeLift

/- # Crossed homomorphisms over a fixed number field -/

namespace PrimeLift
open NumberField IntermediateField

structure Crossed (K: FieldPart) [IsGalois ℚ K] {P: Type} [Group P]
    (A: Gal(K/ℚ) →* MulAut P) where
  val: Absolute → P
  lc: IsLocallyConstant val
  mul: ∀ a b,val (a*b) = val a * A (restrict K a) (val b)

namespace Crossed
variable {K: FieldPart} [IsGalois ℚ K] {P Q: Type} [Group P] [Group Q]
    {A: Gal(K/ℚ) →* MulAut P} {D: Gal(K/ℚ) →* MulAut Q} (F: Crossed K A)

@[simp] theorem one: F.val 1 = 1:=by
  have h:=F.mul 1 1
  rw [one_mul,map_one,map_one,MulAut.one_apply] at h
  exact (mul_left_cancel (show F.val 1 * F.val 1 = F.val 1 * 1 by rw [← h,mul_one]))

theorem left (g: baseGroup K) (b: Absolute): F.val (g.val*b) = F.val g.val * F.val b:=by
  rw [F.mul,(base_iff _ _).mp g.property,map_one,MulAut.one_apply]

noncomputable def down: baseGroup K →* P where
  toFun g:=F.val g.val
  map_one' :=F.one
  map_mul' g h:=F.left g h.val

theorem down_apply (g: baseGroup K): F.down g = F.val g.val:=rfl

theorem down_lc: IsLocallyConstant F.down:=F.lc.comp_continuous continuous_subtype_val

noncomputable def twist (t: Absolute): MulAut P:=
  (A (restrict K t)⁻¹) * (MulAut.conj (F.val t)⁻¹)

theorem conj [NumberField K] (t: Absolute) (g: baseGroup K) :
    F.down (conjugateN t g) = F.twist t (F.down g):=by
  have he: t*(conjugateN t g).val = g.val*t:=by rw [conjugateN_apply]; group
  have hh:=congrArg F.val he
  rw [F.mul,F.left] at hh
  rw [twist,MulAut.mul_apply,MulAut.conj_apply,inv_inv,← map_inv (restrict K)]
  change F.val _ = A (restrict K t⁻¹) ((F.val t)⁻¹ * F.val g.val * F.val t)
  rw [mul_assoc,← hh,inv_mul_cancel_left,map_inv,map_inv,MulAut.inv_apply_self]

theorem invariant [NumberField K]: InvariantKer F.down:=by
  intro t g h
  rw [conj,h,map_one]

noncomputable def compose (π: P →* Q) (h: ∀ a x,π (A a x) = D a (π x)) :
    Crossed K D where
  val g:=π (F.val g)
  lc:=F.lc.comp π
  mul a b:=by rw [F.mul,map_mul,h]

@[simp] theorem compose_down (π: P →* Q) (h: ∀ a x,π (A a x) = D a (π x)) :
    (F.compose π h).down = π.comp F.down:=rfl

def zero (K: FieldPart) [IsGalois ℚ K] {P: Type} [Group P] (A: Gal(K/ℚ) →* MulAut P) :
    Crossed K A where
  val _:=1
  lc:=(IsLocallyConstant.iff_eventually_eq _).mpr fun _ => Filter.Eventually.of_forall fun _ => rfl
  mul _ _:=by rw [map_one,one_mul]

noncomputable def total: Absolute →* SemidirectProduct P Gal(K/ℚ) A where
  toFun g:=⟨F.val g,restrict K g⟩
  map_one' :=SemidirectProduct.ext F.one (map_one _)
  map_mul' a b:=SemidirectProduct.ext (F.mul a b) (map_mul _ _ _)

theorem total_lc [NumberField K]: IsLocallyConstant F.total:=
  F.lc.comp₂ (lc_restrict K) SemidirectProduct.mk

theorem total_surj (h: Function.Surjective F.down): Function.Surjective F.total:=by
  rintro ⟨x,y⟩
  obtain ⟨t,rfl⟩:=(show Function.Surjective (restrict K) from
    AlgEquiv.restrictNormalHom_surjective Omega) y
  obtain ⟨g,hg⟩:=h (x / F.val t)
  exact ⟨g.val*t,SemidirectProduct.ext
    (by change F.val _ = x; rw [F.left,← down_apply,hg,div_mul_cancel])
    (by change restrict K _ = _; rw [map_mul,(base_iff _ _).mp g.property,one_mul])⟩

end Crossed
end PrimeLift

/- # Controlling local images after projection to individual word values -/

namespace PrimeLift
open NumberField IntermediateField
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [Fact p.Prime]
    {P Q: Type} [Group P] [Group Q] {A: Gal(K/ℚ) →* MulAut P}
    (B: Ground K p d)

namespace Ground

def CyclicAt (u: baseGroup K →* P) (s: Outside d): Prop:=
  u (B.τ s) = 1 ∨ ∃ h: SplitAt K s.val,u h.frob ∈ Subgroup.zpowers (u (B.τ s))

def LocalControl (u: baseGroup K →* P): Prop:=∀ s,B.CyclicAt u s

theorem CyclicAt.project {B: Ground K p d} {u: baseGroup K →* P} {s: Outside d}
    (h: B.CyclicAt u s) (f: P →* Q): B.CyclicAt (f.comp u) s:=by
  rcases h with h|⟨a,h⟩
  · left; rw [MonoidHom.comp_apply,h,map_one]
  · obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp h
    exact Or.inr ⟨a,Subgroup.mem_zpowers_iff.mpr ⟨n,by
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← map_zpow,hn]⟩⟩

theorem quiet_at {u: baseGroup K →* P} (hi: InvariantKer u) {s: Outside d} :
    B.Quiet u s ↔ u (B.τ s) = 1:=
  ⟨fun h => (hi.iff 1 _).mp (h 1),fun h t => hi t _ h⟩

theorem dead_at {u: baseGroup K →* P} {s: Outside d} (t: Absolute)
    (h: KilledAt s.val t u): u (conjugateN t (B.τ s)) = 1:=
  h _ _ 0 (B.inertia_at s) (by rw [pow_zero,mul_one]; rfl)

theorem killed_at {u: baseGroup K →* P} {s: Outside d} (hs: SplitAt K s.val) (t: Absolute)
    (h: KilledAt s.val t u): u (conjugateN t hs.frob) = 1:=
  h _ _ 1 ((inertia s.val).one_mem) (by rw [pow_one,one_mul]; rfl)

end Ground

theorem Crossed.safe [Finite P] (F: Crossed K A) (hP: IsPGroup p P)
    {s: Outside d} (hc: B.CyclicAt F.down s) (f: P →* Q) :
    CyclicSafe (f.comp F.down) s.val:=by
  have ho:=B.off s.property
  refine ⟨ho,?_⟩
  rcases hc with hu|⟨hs,hσ⟩
  · left
    intro a ha
    let b: baseGroup K:=⟨a,ho a ha⟩
    obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp ((B.gen s).generates hP F.down F.down_lc b ha)
    have hb: F.down b = 1:=by rw [← hn,show (B.gen s).g = B.τ s from rfl,hu,one_zpow]
    refine ((baseSection K).induce_ker _ _).mpr ⟨b.property,fun i => ?_⟩
    have he: (baseSection K).delta a i = conjugateN ((baseSection K).t i) b:=
      Subtype.ext ((baseSection K).delta_mem b i)
    rw [he,MonoidHom.comp_apply,F.invariant _ _ hb,map_one]
  · right
    intro t
    refine ⟨f (F.twist t (F.down (B.τ s))),fun g a n ha hg => ?_⟩
    let b: baseGroup K:=⟨a,ho a ha⟩
    have h1:=(B.gen s).generates hP F.down F.down_lc b ha
    have h2: F.down (b*hs.frob^n) ∈ Subgroup.zpowers (F.down (B.τ s)):=by
      rw [map_mul,map_pow]
      exact (Subgroup.zpowers _).mul_mem h1 ((Subgroup.zpowers _).pow_mem hσ n)
    obtain ⟨k,hk⟩:=Subgroup.mem_zpowers_iff.mp h2
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨k,?_⟩
    rw [show g = conjugateN t (b*hs.frob^n) from Subtype.ext hg,MonoidHom.comp_apply,
      F.conj,← map_zpow,← map_zpow,hk]

end PrimeLift

/- # Transfer of a scalar character to a crossed homomorphism -/

namespace PrimeLift
open NumberField IntermediateField TameUnits
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p: ℕ} [Fact p.Prime]
    {C P: Type} [CommGroup C] [Group P] {A: Gal(K/ℚ) →* MulAut P}

noncomputable def line (x: C) (h: x ^ p = 1): Target p →* C:=
  MonoidHom.mk' (fun a => x ^ a.toAdd.val)
    fun a b => GaloisLift.valpow_add h a.toAdd b.toAdd

theorem line_apply (x: C) (h: x ^ p = 1) (a: Target p) :
    line x h a = x ^ a.toAdd.val:=rfl

noncomputable instance galFinite (K: FieldPart) [NumberField K] [IsGalois ℚ K] :
    Fintype Gal(K/ℚ):=Fintype.ofFinite _

namespace Crossed

variable (D: Gal(K/ℚ) →* MulAut C) (l: Target p →* C)
    (χ: baseGroup K →* Target p) (hχ: IsLocallyConstant χ)

noncomputable def transfer (hχ: IsLocallyConstant χ): Crossed K D where
  val g:=∏ a: Gal(K/ℚ),D a (l (χ ((baseSection K).delta g a)))
  lc:=(induced_lc χ hχ).comp (fun x => ∏ a: Gal(K/ℚ),D a (l (x.left a)))
  mul g h:=by
    simp_rw [Section.delta_mul,map_mul χ,map_mul l,map_mul (D _)]
    rw [Finset.prod_mul_distrib,map_prod]
    congr 1
    symm
    refine Fintype.prod_equiv (Equiv.mulLeft (restrict K g)) _ _ ?_
    intro a
    change D (restrict K g) (D a _) = D (restrict K g * a)
      (l (χ ((baseSection K).delta h ((restrict K g)⁻¹ * (restrict K g * a)))))
    rw [inv_mul_cancel_left,map_mul D,MulAut.mul_apply]

theorem transfer_entry (g: baseGroup K) :
    (transfer D l χ hχ).down g =
      ∏ a: Gal(K/ℚ),D a (l (χ (conjugateN ((baseSection K).t a) g))):=by
  apply Finset.prod_congr rfl
  intro a _
  rw [show (baseSection K).delta g a = conjugateN ((baseSection K).t a) g from
    Subtype.ext ((baseSection K).delta_mem g a)]

theorem transfer_zero {g: baseGroup K} (h: ∀ t,χ (conjugateN t g) = 1) :
    (transfer D l χ hχ).down g = 1:=by
  rw [transfer_entry]
  exact Finset.prod_eq_one fun a _ => by rw [h,map_one,map_one]

theorem transfer_single {g: baseGroup K} (t: Absolute)
    (h: ∀ b,restrict K b ≠ restrict K t → χ (conjugateN b g) = 1) :
    (transfer D l χ hχ).down g = D (restrict K t) (l (χ (conjugateN t g))):=by
  classical
  rw [transfer_entry,Finset.prod_eq_single (restrict K t)]
  · rw [same_transport χ g ((baseSection K).spec (restrict K t))]
  · intro b _ hb
    rw [h _ (by rw [(baseSection K).spec]; exact hb),map_one,map_one]
  · simp

theorem transfer_identity {g: baseGroup K}
    (h: ∀ b,restrict K b ≠ 1 → χ (conjugateN b g) = 1) :
    (transfer D l χ hχ).down g = l (χ g):=by
  rw [transfer_single D l χ hχ 1 (by rw [map_one]; exact h),map_one,map_one,
    MulAut.one_apply,conjugateN_one]

end Crossed
end PrimeLift

/- # Modifying a crossed homomorphism by a central transfer -/

namespace PrimeLift
open NumberField IntermediateField TameUnits

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [Fact p.Prime]
    {C P: Type} [CommGroup C] [Group P] {A: Gal(K/ℚ) →* MulAut P}
    {D: Gal(K/ℚ) →* MulAut C}

structure CentralMap {K: FieldPart} {P C: Type} [Group P] [CommGroup C]
    (A: Gal(K/ℚ) →* MulAut P) (D: Gal(K/ℚ) →* MulAut C) where
  ι: C →* P
  central: ∀ x y,Commute (ι x) y
  equiv: ∀ a x,ι (D a x) = A a (ι x)

namespace CentralMap
variable (M: CentralMap A D) (F: Crossed K A) (E: Crossed K D)

noncomputable def modify: Crossed K A where
  val g:=F.val g * M.ι (E.val g)
  lc:=F.lc.comp₂ E.lc (fun x y => x * M.ι y)
  mul a b:=by
    rw [F.mul,E.mul,map_mul M.ι,M.equiv,map_mul (A _)]
    rw [mul_assoc,← mul_assoc (A _ _),(M.central _ _).symm.eq,mul_assoc,mul_assoc]

theorem modify_down (g: baseGroup K) :
    (M.modify F E).down g = F.down g * M.ι (E.down g):=rfl

variable (B: Ground K p d) (l: Target p →* C) (χ: baseGroup K →* Target p)
    (hχ: IsLocallyConstant χ)

noncomputable def changeBy (hχ: IsLocallyConstant χ): Crossed K A:=
  M.modify F (Crossed.transfer D l χ hχ)

theorem quiet {s: Outside d} (h: B.Quiet χ s) :
    (M.changeBy F l χ hχ).down (B.τ s) = F.down (B.τ s):=by
  rw [changeBy,modify_down,Crossed.transfer_zero _ _ _ _ h,map_one,mul_one]

theorem off {s: Outside d} (hs: SplitAt K s.val) (h: ∀ t,KilledAt s.val t χ) :
    (M.changeBy F l χ hχ).down hs.frob = F.down hs.frob:=by
  have hz (t: Absolute): χ (conjugateN t hs.frob) = 1:=
    Ground.killed_at (s:=s) hs t (h t)
  rw [changeBy,modify_down,Crossed.transfer_zero _ _ _ _ hz,map_one,mul_one]

theorem pulse {s: Outside d} (h: B.Pulse F.down χ s) :
    ∃ (hs: SplitAt K s.val) (a: Gal(K/ℚ)) (z: Target p),z ≠ 1 ∧
      (M.changeBy F l χ hχ).down (B.τ s) = M.ι (D a (l z)) ∧
      ∃ y: Target p,(M.changeBy F l χ hχ).down hs.frob = M.ι (D a (l y)):=by
  obtain ⟨hs,h0,t,ht,hh⟩:=h
  have h1:=B.dead_at (s:=s) 1 (h0 1)
  have h2:=Ground.killed_at (s:=s) hs 1 (h0 1)
  rw [conjugateN_one] at h1 h2
  refine ⟨hs,restrict K t,_,ht,?_,χ (conjugateN t hs.frob),?_⟩
  · rw [changeBy,modify_down,h1,one_mul,Crossed.transfer_single _ _ _ _ t
      (fun b hb => B.dead_at (s:=s) b (hh b hb))]
  · rw [changeBy,modify_down,h2,one_mul,Crossed.transfer_single _ _ _ _ t
      (fun b hb => Ground.killed_at (s:=s) hs b (hh b hb))]

theorem in_cycle {z: Target p} (hz: z ≠ 1) (y: Target p) :
    ∃ n: ℕ,z ^ n = y:=by
  have hn: z.toAdd ≠ 0:=fun e => hz (Multiplicative.toAdd.injective e)
  refine ⟨(y.toAdd / z.toAdd).val,Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hn]

theorem pulse_cyclic {s: Outside d} (h: B.Pulse F.down χ s) :
    B.CyclicAt (M.changeBy F l χ hχ).down s:=by
  obtain ⟨hs,a,z,hz,he,y,hy⟩:=M.pulse F B l χ hχ h
  obtain ⟨n,rfl⟩:=in_cycle hz y
  right
  refine ⟨hs,?_⟩
  rw [he,hy,map_pow,map_pow,map_pow]
  exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _

end CentralMap
end PrimeLift

/- # Solving and controlling split embedding problems with elementary abelian kernel -/

namespace PrimeLift
open NumberField IntermediateField TameUnits
variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {C: Type} [CommGroup C] {D: Gal(K/ℚ) →* MulAut C}

def centralSelf (D: Gal(K/ℚ) →* MulAut C): CentralMap D D where
  ι:=MonoidHom.id C
  central x y:=mul_comm x y
  equiv _ _:=rfl

theorem Crossed.orbit_mem (F: Crossed K D) {x: C} (hx: x ∈ F.down.range)
    (a: Gal(K/ℚ)): D a x ∈ F.down.range:=by
  obtain ⟨g,rfl⟩:=hx
  obtain ⟨t,ht⟩:=(show Function.Surjective (restrict K) from
    AlgEquiv.restrictNormalHom_surjective Omega) a⁻¹
  refine ⟨conjugateN t g,?_⟩
  rw [F.conj,Crossed.twist,MulAut.mul_apply,MulAut.conj_apply,inv_inv,ht,inv_inv,
    mul_comm (F.val t)⁻¹,mul_assoc,inv_mul_cancel,mul_one]

namespace Ground
variable (B: Ground K p d) (F: Crossed K D) (x: C) (hx: x^p = 1)
    (χ: baseGroup K →* Target p) (hc: IsLocallyConstant χ)

theorem covers_old (G: Crossed K D)
    (he: G = (centralSelf D).changeBy F (line x hx) χ hc)
    (hg: x ∈ G.down.range): F.down.range ≤ G.down.range:=by
  rintro _ ⟨g,rfl⟩
  let E:=Crossed.transfer D (line x hx) χ hc
  have ht: E.down g ∈ G.down.range:=by
    rw [show E = Crossed.transfer D (line x hx) χ hc from rfl,
      Crossed.transfer_entry]
    apply Subgroup.prod_mem
    intro a _
    exact G.orbit_mem (G.down.range.pow_mem hg _) a
  have h: G.down g = F.down g * E.down g:=by rw [he]; rfl
  rw [show F.down g = G.down g / E.down g by rw [h,mul_div_cancel_right]]
  exact G.down.range.div_mem ⟨g,rfl⟩ ht

theorem covers_new {s: Outside d} (h: B.Pulse F.down χ s) :
    x ∈ ((centralSelf D).changeBy F (line x hx) χ hc).down.range:=by
  let G:=(centralSelf D).changeBy F (line x hx) χ hc
  obtain ⟨_,a,z,hz,he,_⟩:=(centralSelf D).pulse F B (line x hx) χ hc h
  obtain ⟨n,hn⟩:=CentralMap.in_cycle hz (PrimeLift.gen p)
  have h1: D a (line x hx z) ∈ G.down.range:=⟨B.τ s,he⟩
  have h2:=G.orbit_mem h1 a⁻¹
  rw [map_inv,MulAut.inv_apply_self] at h2
  have h3:=G.down.range.pow_mem h2 n
  rw [← map_pow,hn,line_apply] at h3
  change x ^ (1: ZMod p).val ∈ G.down.range at h3
  rwa [ZMod.val_one_eq_one_mod,GaloisLift.pow_mod_period hx,pow_one] at h3

theorem add_control [Finite C] [IsTotallyComplex K]
    (hf: B.LocalControl F.down) (x: C) (hx: x^p = 1) :
    ∃ G: Crossed K D,B.LocalControl G.down ∧ F.down.range ≤ G.down.range ∧
      x ∈ G.down.range:=by
  obtain ⟨e,he,hq⟩:=B.bound F.down_lc F.invariant
  obtain ⟨χ,hχ,h1,h2,s,hs⟩:=B.fresh_character F.down_lc F.invariant he hq
  let M:=centralSelf D
  let l:=line x hx
  let G:=M.changeBy F l χ hχ
  have hm: x ∈ G.down.range:=covers_new B F x hx χ hχ (h2 s hs).2
  refine ⟨G,?_,covers_old F x hx χ hχ G rfl hm,hm⟩
  intro r
  by_cases h: B.Quiet χ r
  · have ha:=M.quiet F B l χ hχ h
    by_cases hr: r.val.val ≤ e
    · rcases hf r with h0|⟨hσ,h0⟩
      · exact Or.inl (ha.trans h0)
      · right
        refine ⟨hσ,?_⟩
        rw [show G.down hσ.frob = _ from M.off F l χ hχ hσ (h1 r hr),ha]
        exact h0
    · exact Or.inl (ha.trans ((B.quiet_at F.invariant).mp (hq r (lt_of_not_ge hr))))
  · exact M.pulse_cyclic F B l χ hχ (h2 r h).2

theorem elementary [Finite C] [IsTotallyComplex K] (D: Gal(K/ℚ) →* MulAut C)
    (h: ∀ x: C,x^p = 1) :
    ∃ F: Crossed K D,Function.Surjective F.down ∧ B.LocalControl F.down:=by
  classical
  have H (s: Finset C) :
      ∃ F: Crossed K D,B.LocalControl F.down ∧ ∀ x ∈ s,x ∈ F.down.range:=by
    induction s using Finset.induction_on with
    | empty => exact ⟨Crossed.zero _ _,fun _ => Or.inl rfl,fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert x s _ ih =>
      obtain ⟨F,hf,hs⟩:=ih
      obtain ⟨G,hg,hl,hx⟩:=B.add_control F hf x (h x)
      exact ⟨G,hg,fun y hy => (Finset.mem_insert.mp hy).elim
        (fun h => h.symm ▸ hx) (fun h => hl (hs y h))⟩
  let: Fintype C:=Fintype.ofFinite _
  obtain ⟨F,hf,hs⟩:=H Finset.univ
  exact ⟨F,fun x => hs x (Finset.mem_univ _),hf⟩

end Ground
end PrimeLift

/- # Functoriality of word maps under substitution and quotient -/

namespace PrimeLift.Word
variable {P Q H I J R: Type} [Group P] [Group Q] [Group R] [Group H]

theorem ext {f g: words P I →* Q} (h: ∀ i,f (letter P i) = g (letter P i)) :
    f = g:=by
  apply MonoidHom.ext
  rintro ⟨w,hw⟩
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩:=hx; exact h i
  | one => exact (map_one f).trans (map_one g).symm
  | mul a b ha hb h1 h2 =>
    change f (⟨a,ha⟩ * ⟨b,hb⟩) = g (⟨a,ha⟩ * ⟨b,hb⟩)
    rw [map_mul,map_mul,h1,h2]
  | inv a ha h1 =>
    change f (⟨a,ha⟩⁻¹) = g (⟨a,ha⟩⁻¹)
    rw [map_inv,map_inv,h1]

theorem subst_mem (f: I → words P J) (w: words P I) :
    (fun x: J → P => w.val (fun i => (f i).val x)) ∈ words P J:=by
  obtain ⟨w,hw⟩:=w
  dsimp only
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩:=hx; exact (f i).property
  | one => exact (words P J).one_mem
  | mul _ _ _ _ h1 h2 => exact (words P J).mul_mem h1 h2
  | inv _ _ h => exact (words P J).inv_mem h

def subst (f: I → words P J): words P I →* words P J:=
  MonoidHom.mk' (fun w => ⟨_,subst_mem f w⟩) (fun _ _ => rfl)

@[simp] theorem subst_letter (f: I → words P J) (i: I): subst f (letter P i) = f i:=rfl

theorem subst_as_word (w: words P I) :
    (fun f: I → words P J => subst f w) ∈ words (↥(words P J)) I:=by
  obtain ⟨w,hw⟩:=w
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩:=hx; exact (letter (↥(words P J)) i).property
  | one => exact (words (↥(words P J)) I).one_mem
  | mul _ _ _ _ h1 h2 => exact (words (↥(words P J)) I).mul_mem h1 h2
  | inv _ _ h => exact (words (↥(words P J)) I).inv_mem h

variable (π: P →* Q) (hπ: Function.Surjective π)

theorem natural (w: words P I) :
    ∃ v: words Q I,∀ x: I → P,v.val (π ∘ x) = π (w.val x):=by
  obtain ⟨w,hw⟩:=w
  dsimp only
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩:=hx; exact ⟨letter Q i,fun _ => rfl⟩
  | one => exact ⟨1,fun _ => (map_one π).symm⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨a,ha⟩:=ha
    obtain ⟨b,hb⟩:=hb
    exact ⟨a*b,fun x => (congrArg₂ (·*·) (ha x) (hb x)).trans (map_mul π _ _).symm⟩
  | inv _ _ ha =>
    obtain ⟨a,ha⟩:=ha
    exact ⟨a⁻¹,fun x => (congrArg Inv.inv (ha x)).trans (map_inv π _).symm⟩

include hπ in
theorem eq_from_lifts {u v: words Q I}
    (h: ∀ x: I → P,u.val (π ∘ x) = v.val (π ∘ x)): u = v:=by
  obtain ⟨a,ha⟩:=hπ.hasRightInverse
  apply Subtype.ext
  funext y
  have he: π ∘ (a ∘ y) = y:=funext fun i => ha (y i)
  exact he ▸ h (a ∘ y)

noncomputable def push (hπ: Function.Surjective π) (I: Type) :
    words P I →* words Q I:=
  MonoidHom.mk' (fun w => (natural π w).choose) (fun a b => by
    apply eq_from_lifts π hπ
    intro x
    exact ((natural π (a*b)).choose_spec x).trans
      ((map_mul π _ _).trans (congrArg₂ (·*·) ((natural π a).choose_spec x).symm
        ((natural π b).choose_spec x).symm)))

theorem push_apply (w: words P I) (x: I → P) :
    (push π hπ I w).val (π ∘ x) = π (w.val x):=(natural π w).choose_spec x

@[simp] theorem push_letter (i: I) :
    push π hπ I (letter P i) = letter Q i:=
  eq_from_lifts π hπ fun x => push_apply π hπ _ x

theorem push_surj (I: Type): Function.Surjective (push π hπ I):=by
  intro w
  obtain ⟨v,hv⟩:=lift_word π w
  exact ⟨v,eq_from_lifts π hπ fun x => (push_apply π hπ v x).trans (hv x)⟩

end PrimeLift.Word

/- # The Frattini property of a nontrivial p-group word quotient -/

namespace PrimeLift.Word
open TameUnits

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60eafc3ba88882dbcc8ac77d90ba315b5e1c9dce/proofs/mo-131045.lean#L201-L228 (via LTS Wiki)
private theorem maximal_quotient_card {G: Type} [Group G] [Finite G]
    {p: ℕ} [hp: Fact p.Prime] (hG: IsPGroup p G)
    (M: Subgroup G) (hM: IsCoatom M) [M.Normal]: Nat.card (G ⧸ M) = p:=by
  rcases (hG.to_quotient M).card_eq_or_dvd with h1 | hdvd
  · exact (hM.ne_top (QuotientGroup.subgroup_eq_top_of_subsingleton M
      (Nat.card_eq_one_iff_unique.mp h1).1)).elim
  · obtain ⟨H,hH⟩:=Sylow.exists_subgroup_card_pow_prime (G:=G ⧸ M) p (n:=1)
      (by simpa using hdvd)
    have hle:=QuotientGroup.le_comap_mk' M H
    rcases hM.le_iff.mp hle with htop | hbot
    · have h: H = ⊤ :=by
        apply top_unique
        intro q _
        obtain ⟨x,rfl⟩:=QuotientGroup.mk'_surjective M q
        show x ∈ H.comap (QuotientGroup.mk' M)
        rw [htop]
        exact Subgroup.mem_top _
      rw [h,Subgroup.card_top,pow_one] at hH
      exact hH
    · have h: H = ⊥ :=by
        apply bot_unique
        intro q hq
        obtain ⟨x,rfl⟩:=QuotientGroup.mk'_surjective M q
        have hx: x ∈ H.comap (QuotientGroup.mk' M):=hq
        rw [hbot] at hx
        exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
      rw [h,Subgroup.card_bot,pow_one] at hH
      exact (ne_of_gt hp.out.one_lt hH.symm).elim

variable {P Q I G: Type} [Group P] [Group Q] [Group G] {p: ℕ} [Fact p.Prime]

theorem proper_character [Finite P] (hP: IsPGroup p P) {H: Subgroup P} (h: H ≠ ⊤) :
    ∃ χ: P →* Target p,H ≤ χ.ker ∧ χ ≠ 1:=by
  obtain ⟨M,hM,hm⟩:=(eq_top_or_exists_le_coatom H).resolve_left h
  have hn:=(Group.isNilpotent_of_finite_tfae (G:=P)).out 0 2
  let: M.Normal:=hn.mp hP.isNilpotent M hM
  let e: P ⧸ M ≃* Target p:=mulEquivOfPrimeCardEq (maximal_quotient_card hP M hM) (cycle_card p)
  let χ:=e.toMonoidHom.comp (QuotientGroup.mk' M)
  have hk: χ.ker = M:=by
    ext a
    change e (a: P ⧸ M) = 1 ↔ _
    rw [← map_one e,e.injective.eq_iff,QuotientGroup.eq_one_iff]
  exact ⟨χ,by rw [hk]; exact hm,fun he => hM.ne_top (hk.symm.trans (MonoidHom.ker_eq_top_iff.mpr he))⟩

theorem characters_kill [Finite Q] [Nontrivial Q] (hQ: IsPGroup p Q)
    (π: P →* Q) (hπ: Function.Surjective π) (χ: words P I →* Target p) :
    (push π hπ I).ker ≤ χ.ker:=by
  obtain ⟨Z,_,hz⟩:=central_prime hQ
  let e: Target p ≃* Z:=mulEquivOfPrimeCardEq (cycle_card p) hz
  let j:=Z.subtype.comp e.toMonoidHom
  have hj: Function.Injective j:=Z.subtype_injective.comp e.injective
  let x (i: I):=j (χ (letter P i))
  have he: j.comp χ = (value x).comp (push π hπ I):=by
    apply ext
    intro i
    simp only [MonoidHom.comp_apply,push_letter,value_letter]
    rfl
  intro w hw
  apply MonoidHom.mem_ker.mpr
  apply hj
  rw [← MonoidHom.comp_apply,he,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hw,map_one,map_one]

theorem full_of_push [Finite P] [Finite Q] [Nontrivial Q] [Finite I]
    (hP: IsPGroup p P) (hQ: IsPGroup p Q) (π: P →* Q) (hπ: Function.Surjective π)
    {f: G →* words P I} (hf: Function.Surjective ((push π hπ I).comp f)) :
    Function.Surjective f:=by
  apply MonoidHom.range_eq_top.mp
  by_contra hn
  obtain ⟨χ,hχ,he⟩:=proper_character (words_p_group hP I) hn
  apply he
  apply MonoidHom.ext
  intro w
  obtain ⟨a,ha⟩:=hf (push π hπ I w)
  have hh: f a / w ∈ (push π hπ I).ker:=by
    rw [MonoidHom.mem_ker,map_div,div_eq_one]
    exact ha
  have hc:=MonoidHom.mem_ker.mp (characters_kill hQ π hπ χ hh)
  rw [map_div,div_eq_one] at hc
  exact hc.symm.trans (show χ (f a) = 1 from hχ ⟨a,rfl⟩)

end PrimeLift.Word

/- # Simultaneous substitution on regular orbits of generators -/

namespace PrimeLift.Word

variable (P I H: Type) [Group P] [Group H]

abbrev W:=↥(words P (I × H))

def shift (h: H): W P I H →* W P I H:=
  subst (fun i => letter P (i.1,h*i.2))

theorem shift_mul (a b: H): shift P I H (a*b) = (shift P I H a).comp (shift P I H b):=by
  apply ext
  rintro ⟨i,k⟩
  simp [shift,mul_assoc]

theorem shift_one: shift P I H 1 = MonoidHom.id _:=by
  apply ext
  rintro ⟨i,k⟩
  simp [shift]

def orbit (h: H): MulAut (W P I H) where
  toFun:=shift P I H h
  invFun:=shift P I H h⁻¹
  left_inv x:=by
    rw [← MonoidHom.comp_apply,← shift_mul,inv_mul_cancel,shift_one,MonoidHom.id_apply]
  right_inv x:=by
    rw [← MonoidHom.comp_apply,← shift_mul,mul_inv_cancel,shift_one,MonoidHom.id_apply]
  map_mul' :=map_mul _

def action: H →* MulAut (W P I H):=
  MonoidHom.mk' (orbit P I H) (fun a b =>
    MulEquiv.ext fun w => DFunLike.congr_fun (shift_mul P I H a b) w)

@[simp] theorem action_letter (h: H) (i: I × H) :
    action P I H h (letter P i) = letter P (i.1,h*i.2):=rfl

variable {P I H} {Q L: Type} [Group Q] [DecidableEq L]

def fold (P I H: Type) [Group P] (s: Finset L): W P (L × I) H →* W P I H:=
  subst (fun a => if a.1.1 ∈ s then letter P (a.1.2,a.2) else 1)

@[simp] theorem fold_letter (s: Finset L) (a: (L × I) × H) :
    fold P I H s (letter P a) = if a.1.1 ∈ s then letter P (a.1.2,a.2) else 1:=rfl

theorem fold_empty (w: W P (L × I) H): fold P I H (∅ : Finset L) w = 1:=by
  have he: fold P I H (∅ : Finset L) = 1:=by apply ext; intro; simp
  rw [he,MonoidHom.one_apply]

theorem fold_surj (P I H: Type) [Group P] {s: Finset L} (hs: s.Nonempty) :
    Function.Surjective (fold P I H s):=by
  obtain ⟨a,ha⟩:=hs
  let j:=subst (fun i: I × H => letter P ((a,i.1),i.2))
  have h: (fold P I H s).comp j = MonoidHom.id _:=by
    apply ext
    rintro ⟨i,t⟩
    simp [j,ha]
  exact fun w => ⟨j w,DFunLike.congr_fun h w⟩

theorem fold_action (s: Finset L) (h: H) (w: W P (L × I) H) :
    fold P I H s (action P _ H h w) = action P I H h (fold P I H s w):=by
  have he: (fold P I H s).comp (action P _ H h).toMonoidHom =
      (action P I H h).toMonoidHom.comp (fold P I H s):=by
    apply ext
    rintro ⟨⟨a,i⟩,b⟩
    by_cases ha: a ∈ s <;> simp [ha]
  exact DFunLike.congr_fun he w

variable (π: P →* Q) (hπ: Function.Surjective π)
theorem push_action (h: H) (w: W P I H) :
    push π hπ _ (action P I H h w) = action Q I H h (push π hπ _ w):=by
  have he: (push π hπ _).comp (action P I H h).toMonoidHom =
      (action Q I H h).toMonoidHom.comp (push π hπ _):=by
    apply ext
    intro i
    simp
  exact DFunLike.congr_fun he w

theorem fold_push (s: Finset L) (w: W P (L × I) H) :
    fold Q I H s (push π hπ _ w) = push π hπ _ (fold P I H s w):=by
  have he: (fold Q I H s).comp (push π hπ _) = (push π hπ _).comp (fold P I H s):=by
    apply ext
    rintro ⟨⟨a,i⟩,b⟩
    by_cases ha: a ∈ s <;> simp [ha]
  exact DFunLike.congr_fun he w

end PrimeLift.Word

/- # Degree and simultaneous vanishing for equivariant folds -/

namespace PrimeLift
open Finset

theorem Low.reindex {J I R: Type} [DecidableEq J] [DecidableEq I] [Fintype J]
    [AddCommMonoid R] {k: ℕ} {f: Finset J → R} (h: Low k f) (b: J → I) :
    Low k (fun s: Finset I => f (univ.filter fun i => b i ∈ s)):=by
  induction h with
  | term t ht r =>
    have eq (s: Finset I): t ⊆ univ.filter (fun i => b i ∈ s) ↔ t.image b ⊆ s:=by
      simp [Finset.subset_iff]
    simp only [eq]
    exact Low.term _ (card_image_le.trans ht) r
  | add _ _ hf hg => exact hf.add hg

variable {P I H: Type} [Group P] [Group H] {p: ℕ} [hp: Fact p.Prime]

def Word.Degree (p k: ℕ) (P I H: Type) [Group P]: Prop:=
  ∀ {L: Type} [Finite L] [DecidableEq L] (w: W P (L × I) H) (f: W P I H → ZMod p),
    Low k (fun s => f (fold P I H s w))

theorem Word.degree [Finite P] (hP: IsPGroup p P) (I H: Type) [Finite I] [Finite H] :
    ∃ k,Degree p k P I H:=by
  classical
  obtain ⟨k,hk⟩:=word_degree (words_p_group hP (I × H))
  refine ⟨k,?_⟩
  intro L hL _ w f
  letI:=Fintype.ofFinite ((L × I) × H)
  let x (a: (L × I) × H):=letter P (a.1.2,a.2)
  let u: words (W P I H) ((L × I) × H):=⟨_,subst_as_word w⟩
  have he:=(hk x 1 u f).reindex (fun a => a.1.1)
  have eq (s: Finset L): toggle x 1 (univ.filter fun a => a.1.1 ∈ s) =
      (fun a: (L × I) × H => if a.1.1 ∈ s then letter P (a.1.2,a.2) else 1):=by
    funext a
    simp [toggle,x]
  simp only [eq] at he
  exact he

theorem common_zero (p: ℕ) [h: Fact p.Prime] (k: ℕ) (C: Type) [Finite C] :
    ∃ n: ℕ,∀ c: Finset (Fin n) → C,∃ s: Finset (Fin n),s.Nonempty ∧
      ∀ {V: Type} [AddCommGroup V] (_: ∀ v: V,p • v = 0) (f: C → V),
        (∀ t,k < t.card → diff (f ∘ c) t = 0) → f (c s) = f (c ∅):=by
  obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt k h.out.one_lt
  obtain ⟨n,hn⟩:=simultaneous C (p^m) (p^m)
  refine ⟨n,fun c => ?_⟩
  obtain ⟨s,_,hs,he⟩:=hn (univ: Finset (Fin n)) (by simp) c
  refine ⟨s,card_pos.mp (hs.symm ▸ pow_pos h.out.pos _),?_⟩
  intro V _ hv f hf
  exact prime_power_difference h.out hv hs (f ∘ c)
    (fun a ha b hb e => congrArg f (he a ha b hb e ((card_le_card ha).trans_eq hs)))
    (hf s (hs.symm ▸ hm))

theorem scalar_zero (p: ℕ) [Fact p.Prime] (k: ℕ) (C: Type) [Finite C] :
    ∃ n: ℕ,∀ c: Finset (Fin n) → C,∃ s: Finset (Fin n),s.Nonempty ∧
      ∀ f: C → ZMod p,Low k (f ∘ c) → f (c s) = f (c ∅):=by
  obtain ⟨n,hn⟩:=common_zero p k C
  refine ⟨n,fun c => ?_⟩
  obtain ⟨s,hs,he⟩:=hn c
  exact ⟨s,hs,fun f hf => he (fun v: ZMod p => by simp [nsmul_eq_mul]) f
    fun _ ht => hf.diff_eq_zero ht⟩

end PrimeLift

/- # Central quotient of the word group,and the degree of the scalar classes -/

namespace PrimeLift.Layer
open Word
variable {p: ℕ} {P Q I H J L Γ: Type} [Group P] [Group Q]
    (D: Layer p P Q)

noncomputable abbrev projW (J: Type):=push D.π D.onto J
theorem projW_surj (J: Type): Function.Surjective (D.projW J):=
  push_surj D.π D.onto J

theorem projW_eq {a b: words P J} :
    D.projW J a = D.projW J b ↔ ∀ x: J → P,D.π (a.val x) = D.π (b.val x):=by
  constructor
  · intro h x
    rw [← push_apply D.π D.onto,← push_apply D.π D.onto b]
    exact congrArg (fun w: words Q J => w.val (D.π ∘ x)) h
  · intro h
    apply eq_from_lifts D.π D.onto
    intro x
    rw [push_apply,push_apply,h]

theorem projW_one {a: words P J} :
    D.projW J a = 1 ↔ a ∈ D.kernel J:=by
  rw [← map_one (D.projW J),D.projW_eq]
  exact forall_congr' fun x => by
    change D.π _ = D.π 1 ↔ D.π _ = 1
    rw [map_one]

noncomputable def secW (a: words Q J):=(D.projW_surj J a).choose
theorem secW_eq (a: words Q J): D.projW J (D.secW a) = a:=(D.projW_surj J a).choose_spec

theorem projW_err [Group Γ] {u: Γ →* words Q J} {f: Γ → words P J}
    (he: ∀ a,D.projW J (f a) = u a) (a b: Γ): err f a b ∈ D.kernel J:=by
  apply D.projW_one.mp
  rw [err,map_mul,map_mul,map_inv,he,he,he,map_mul,mul_inv_cancel]

theorem diff_fold [Group Γ] [TopologicalSpace Γ] [Finite L] [DecidableEq L]
    {k: ℕ} (hk: Degree p k P I H) (f: Γ → W P (L × I) H)
    (x: I × H → P) {s: Finset L} (hs: k < s.card) :
    diff (fun t => obstruction D.z (fun a => (fold P I H t (f a)).val x)) s = 0:=by
  let φ:=QuotientAddGroup.mk' (boundaries p Γ)
  let c (t: Finset L) (ab: Γ × Γ):=D.z ((fold P I H t (err f ab.1 ab.2)).val x)
  have he: diff c s = 0:=by
    ext ab
    rw [diff_apply]
    exact (hk (err f ab.1 ab.2) (fun w => D.z (w.val x))).diff_eq_zero hs
  have e: φ (diff c s) = 0:=by rw [he,map_zero]
  have eq (t: Finset L): obstruction D.z (fun a => (fold P I H t (f a)).val x) = φ (c t):=by
    apply congrArg φ
    funext ab
    simp only [c,err,map_mul,map_inv]
    rfl
  simp only [eq]
  simpa only [diff,map_sum,map_zsmul] using e

end PrimeLift.Layer

/- # Simultaneous lifting of every word on the subgroup fixing the base -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)

noncomputable abbrev RegularWords (K: FieldPart) [IsGalois ℚ K] (P I: Type) [Group P]:=
  Crossed K (action P I Gal(K/ℚ))

def Ground.AllRanks (P: Type) [Group P]: Prop:=
  ∀ (I: Type) [Finite I],∃ F: RegularWords K P I,Function.Surjective F.down ∧
    B.LocalControl F.down

namespace Layer
variable (D: Layer p P Q)

def OnBase: Prop:=∀ (I: Type) [Finite I],
  ∃ (F: RegularWords K Q I) (f: baseGroup K →* W P I Gal(K/ℚ)),
    Function.Surjective F.down ∧ B.LocalControl F.down ∧
    IsLocallyConstant f ∧ ∀ a,D.projW _ (f a) = F.down a

theorem class_mem [Finite Q] (hQ: IsPGroup p Q) {S: Set (Defect p (baseGroup K))}
    (hS: ∀ u: baseGroup K →* Q,IsLocallyConstant u →
      (∀ q: Nat.Primes,d < q.val → CyclicSafe u q) → D.relClass u ∈ S)
    [Finite L] [DecidableEq L] [Finite I]
    (F: RegularWords K Q (L × I)) (hc: B.LocalControl F.down)
    (f: baseGroup K → W P (L × I) Gal(K/ℚ)) (hf: IsLocallyConstant f)
    (he: ∀ a,D.projW _ (f a) = F.down a) (t: Finset L) (x: I × Gal(K/ℚ) → P) :
    obstruction D.z (fun a => (fold P I Gal(K/ℚ) t (f a)).val x) ∈ S:=by
  let π:=(value (D.π ∘ x)).comp (fold Q I Gal(K/ℚ) t)
  let u:=π.comp F.down
  have hu: IsLocallyConstant u:=F.down_lc.comp π
  have h: D.relClass u ∈ S:=hS u hu fun q hq =>
    F.safe B (words_p_group hQ _) (hc ⟨q,hq⟩) π
  have ha (a: baseGroup K): D.π ((fold P I Gal(K/ℚ) t (f a)).val x) = u a:=by
    change _ = (fold Q I Gal(K/ℚ) t (F.down a)).val (D.π ∘ x)
    rw [← he,fold_push,push_apply]
  exact (D.obstruction_same (hf.comp (fun w => (fold P I Gal(K/ℚ) t w).val x))
    (hu.comp D.sec) u ha (fun a => D.sec_spec _)).symm ▸ h

end Layer
end PrimeLift

/- # Killing inertia also at nonsplit places -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)
open IsDedekindDomain
open scoped Pointwise

variable {q: Nat.Primes}

theorem inert_power_conj {a: Absolute} (ha: Inert q a) (n: ℕ) :
    Inert q (sigma q ^ n * a * (sigma q ^ n)⁻¹):=by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ']
    convert conjugate_inert ih using 1
    group

theorem match_places {a b: Absolute} (he: above K q a = above K q b) :
    ∃ (g: Absolute) (n: ℕ) (c: baseGroup K),Inert q g ∧ b = g*sigma q^n*a*c.val:=by
  rw [action_above_one q a,action_above_one q b] at he
  let s:=restrict K b * (restrict K a)⁻¹
  have hs: translate s (above K q 1) = above K q 1:=by
    unfold s
    erw [translate_mul,he,← translate_mul,mul_inv_cancel,translate_one]
  have h: s • (above K q 1).asIdeal = (above K q 1).asIdeal:=
    (translate_ideal s _).trans (congrArg HeightOneSpectrum.asIdeal hs)
  obtain ⟨g,n,hg,hgn⟩:=decomposition K q s (by
    intro x hx
    have hw: ∀ y: 𝓞 K,y ∈ (above K q 1).asIdeal ↔ at_field K q y = 0:=by
      intro y
      rw [above_iff,place_map_action,map_one,one_smul]
    rw [← hw,← h,Ideal.smul_mem_pointwise_smul_iff,hw]
    exact hx)
  refine ⟨g,n,⟨(g*sigma q^n*a)⁻¹*b,(base_iff _ _).mpr ?_⟩,hg,(mul_inv_cancel_left _ _).symm⟩
  rw [map_mul,map_inv,map_mul,hgn,show s = _ from rfl,inv_mul_cancel_right,inv_mul_cancel]

theorem Ground.same_place [Finite Q] (hQ: IsPGroup p Q) {u: baseGroup K →* Q}
    (hu: IsLocallyConstant u) {s: Outside d} {a b: Absolute}
    (he: above K s.val a = above K s.val b)
    (h: u (conjugateN b (B.τ s)) = 1): u (conjugateN a (B.τ s)) = 1:=by
  obtain ⟨g,n,c,hg,rfl⟩:=match_places he
  let y:=g*sigma s.val^n
  have hl: Inert s.val (y*(B.τ s).val*y⁻¹):=by
    have h' :=inert_power_conj (B.inertia_at s) n
    have hh:=(inertia s.val).mul_mem ((inertia s.val).mul_mem hg h')
      ((inertia s.val).inv_mem hg)
    change Inert s.val (g * (sigma s.val ^ n * (B.τ s).val * (sigma s.val ^ n)⁻¹) * g⁻¹) at hh
    convert hh using 1
    unfold y
    group
  have hh:=(B.silent_gen hQ hu s _).mpr h (c⁻¹*conjugateN a (B.τ s)*c) _ hl (by
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,conjugateN_apply]
    change c.val⁻¹ * (a⁻¹ * (B.τ s).val * a) * c.val = (y*a*c.val)⁻¹ * _ * _
    unfold y
    group)
  rw [map_mul,map_mul,map_inv,mul_assoc,inv_mul_eq_iff_eq_mul,mul_one] at hh
  exact mul_right_cancel (hh.trans (one_mul _).symm)

theorem Ground.finite_bad {u: baseGroup K →* Q} (hu: IsLocallyConstant u) :
    {s: Outside d | ¬ B.Quiet u s}.Finite:=by
  let f:=induced u
  have hf:=finite_ramification f (induced_lc u hu)
  apply (hf.preimage (show Set.InjOn (Subtype.val: Outside d → Nat.Primes) _ from
    Subtype.val_injective.injOn)).subset
  intro s hs
  refine ⟨_,B.inertia_at s,?_⟩
  intro e
  rw [map_one] at e
  apply hs
  intro t
  have hh: f (conjugateN t (B.τ s)).val = 1:=by
    rw [conjugateN_apply,map_mul,map_mul,map_inv,e,mul_one,inv_mul_cancel]
  exact ((baseSection K).induce_left u _).symm.trans (congrArg (fun a => a.left 1) hh)

end PrimeLift

/- # Prescribing central inertia for one transporter per prime of K -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)
open RamificationRank

noncomputable def placeRep (K: FieldPart) [NumberField K] [IsGalois ℚ K]
    (s: Outside d) (t: Absolute):=transport (above K s.val t)

theorem placeRep_spec (K: FieldPart) [NumberField K] [IsGalois ℚ K]
    (s: Outside d) (t: Absolute): above K s.val (placeRep K s t) = above K s.val t:=by
  have h:=represented (above K s.val t)
  rw [rational_above] at h
  exact h

theorem Ground.prescribe_reps (f: Outside d → Absolute → Target p)
    (hf: {s | ∃ a,f s a ≠ 1}.Finite) :
    ∃ χ: baseGroup K →* Target p,IsLocallyConstant χ ∧
      ∀ s t,χ (conjugateN (placeRep K s t) (B.τ s)) = f s (placeRep K s t):=by
  classical
  choose n hn he using fun s t => B.set_order s t (f s t)
  let r (v: PrimeOf K) (hv: v ∉ sites K d): Outside d:=⟨rational v,lt_of_not_ge hv⟩
  let a (v: PrimeOf K):=if hv: v ∉ sites K d then n (r v hv) (transport v) else 0
  have ha: {v | a v ≠ 0}.Finite:=by
    apply (finite_above (K:=K) (hf.image Subtype.val)).subset
    intro v hv
    by_cases ho: v ∉ sites K d
    · exact ⟨r v ho,⟨transport v,fun hh =>
        hv (by rw [show a v = _ from dif_pos ho,hn _ _ hh])⟩,rfl⟩
    · exact (hv (dif_neg ho)).elim
  obtain ⟨x,hx⟩:=B.principal.prescribe a ha
  refine ⟨Kummer.map B.primitive x,Kummer.lc B.primitive x,fun s t => he _ _ _ ?_⟩
  let v:=above K s.val t
  have hv: v ∉ sites K d:=mt (above_sites _ _ _).mp s.property.not_ge
  have hr: r v hv = s:=Subtype.ext (rational_above _ _)
  rw [placeRep_spec,hx v hv,show a v = _ from dif_pos hv,hr]
  rfl

theorem Layer.prescribe_kernel [Finite P] [Finite I] (D: Layer p P Q)
    (f: Outside d → Absolute → words P I) (hf: {s | ∃ a,f s a ≠ 1}.Finite)
    (hk: ∀ s t,f s t ∈ D.kernel I) :
    ∃ v: baseGroup K →* words P I,IsLocallyConstant v ∧ (∀ a,v a ∈ D.kernel I) ∧
      ∀ s t,v (conjugateN (placeRep K s t) (B.τ s)) = f s (placeRep K s t):=by
  let c (x: I → P) (s: Outside d) (t: Absolute):=Multiplicative.ofAdd (D.code (f s t) x)
  have hc (x): {s | ∃ t,c x s t ≠ 1}.Finite:=by
    refine hf.subset ?_
    rintro s ⟨t,ht⟩
    exact ⟨t,fun he => ht (by unfold c; rw [he]; exact congrArg Multiplicative.ofAdd D.zero)⟩
  choose χ hχ hh using fun x => B.prescribe_reps (c x) (hc x)
  let b (a: baseGroup K) (x: I → P):=(χ x a).toAdd
  have hb: IsLocallyConstant b:=locally_constant_pi fun x => (hχ x).comp Multiplicative.toAdd
  obtain ⟨g,hg,ha,hr⟩:=D.retract I
  let v: baseGroup K →* words P I:=MonoidHom.mk' (g ∘ b) (fun a a' => by
    have e: b (a*a') = b a + b a' :=by funext x; simp [b]
    exact (congrArg g e).trans (ha _ _))
  refine ⟨v,hb.comp g,fun _ => hg _,fun s t => ?_⟩
  have e: b (conjugateN (placeRep K s t) (B.τ s)) = D.code (f s (placeRep K s t)):=by
    funext x
    exact congrArg Multiplicative.toAdd (hh x s t)
  exact (congrArg g e).trans (hr _ (hk _ _))

end PrimeLift

/- # A canonical action on the lifted group by conjugation -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)
namespace Layer
variable (D: Layer p P Q) (F: RegularWords K Q I)

theorem ker_ratio {J: Type} {x y: words P J} (h: D.projW J x = D.projW J y) :
    x*y⁻¹ ∈ D.kernel J:=
  D.projW_one.mp (by rw [map_mul,map_inv,h,mul_inv_cancel])

theorem conj_eq {J: Type} {x y: words P J} (h: D.projW J x = D.projW J y)
    (z: words P J): x * z * x⁻¹ = y * z * y⁻¹:=by
  let r:=x*y⁻¹
  calc
    _ = r * (y*z*y⁻¹) * r⁻¹:=by unfold r; group
    _ = _:=by rw [D.commute (D.ker_ratio h),mul_inv_cancel_right]

noncomputable def turn (a: Absolute): MulAut (W P I Gal(K/ℚ)):=
  MulAut.conj (D.secW (F.val a)) * action P I _ (restrict K a)

theorem turn_eq (a: Absolute) {y: W P I Gal(K/ℚ)} (hy: D.projW _ y = F.val a)
    (w: W P I Gal(K/ℚ)) :
    D.turn F a w = y * action P I _ (restrict K a) w * y⁻¹:=
  D.conj_eq ((D.secW_eq _).trans hy.symm) _

theorem turn_mul (a b: Absolute) (w: W P I Gal(K/ℚ)) :
    D.turn F (a*b) w = D.turn F a (D.turn F b w):=by
  let x:=D.secW (F.val a)
  let y:=D.secW (F.val b)
  have h: D.projW _ (x * action P I _ (restrict K a) y) = F.val (a*b):=by
    rw [map_mul,push_action,show D.projW _ x = _ from D.secW_eq _,
      show D.projW _ y = _ from D.secW_eq _,F.mul]
  rw [D.turn_eq F _ h,D.turn_eq F a (D.secW_eq _),D.turn_eq F b (D.secW_eq _),
    map_mul (restrict K),map_mul (action P I _),MulAut.mul_apply,
    map_mul,map_mul,map_inv,mul_inv_rev]
  simp only [x,y,mul_assoc]

theorem turn_base {f: baseGroup K →* W P I Gal(K/ℚ)}
    (he: ∀ a,D.projW _ (f a) = F.down a) (a: baseGroup K) (w: W P I Gal(K/ℚ)) :
    D.turn F a.val w = f a * w * (f a)⁻¹:=by
  rw [D.turn_eq F _ (he a),(base_iff _ _).mp a.property,map_one,MulAut.one_apply]

theorem turn_compat (t: Absolute) (a: baseGroup K) {y: W P I Gal(K/ℚ)}
    (hy: D.projW _ y = F.down (conjugateN t a)) :
    D.projW _ (D.turn F t y) = F.down a:=by
  have he: t*(conjugateN t a).val = a.val*t:=by rw [conjugateN_apply]; group
  have hh:=congrArg F.val he
  rw [F.mul,F.left] at hh
  rw [D.turn_eq F t (D.secW_eq _),map_mul,map_inv,map_mul,push_action,D.secW_eq,hy,
    F.down_apply,hh,mul_inv_cancel_right]
  rfl

theorem turn_transport {f: baseGroup K →* W P I Gal(K/ℚ)}
    (he: ∀ a,D.projW _ (f a) = F.down a) (a: baseGroup K)
    {t b: Absolute} (h: restrict K t = restrict K b) :
    D.turn F t (f (conjugateN t a)) = D.turn F b (f (conjugateN b a)):=by
  let c: baseGroup K:=⟨t⁻¹*b,(base_iff _ _).mpr (by rw [map_mul,map_inv,h,inv_mul_cancel])⟩
  have hh: b = t*c.val:=(mul_inv_cancel_left t b).symm
  rw [hh,D.turn_mul,conjugateN_mul,conjugateN_mem,D.turn_base F he,map_mul f,map_mul f,map_inv f]
  group

end Layer
end PrimeLift

/- # Normalizing the restriction of a lift on all tame inertia -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)
namespace Layer
variable (D: Layer p P Q) (F: RegularWords K Q I)
variable {f: baseGroup K →* W P I Gal(K/ℚ)}

theorem turn_one (w: W P I Gal(K/ℚ)): D.turn F 1 w = w:=
  (D.turn F 1).injective ((D.turn_mul F 1 1 w).symm.trans (by rw [one_mul]))

def Aligned (f: baseGroup K →* W P I Gal(K/ℚ)): Prop:=
  ∀ s: Outside d,
    (F.down (B.τ s) = 1 → f (B.τ s) = 1) ∧
    ∀ t: Absolute,D.turn F t (f (conjugateN t (B.τ s))) = f (B.τ s)

theorem kernel_change {I: Type} {w v: baseGroup K →* words P I}
    (hw: IsLocallyConstant w) (hv: IsLocallyConstant v) (hk: ∀ a,v a ∈ D.kernel I) :
    ∃ g: baseGroup K →* words P I,IsLocallyConstant g ∧ (∀ a,D.projW _ (g a) = D.projW _ (w a))
      ∧ ∀ a,g a = v a * w a:=by
  let g:=MonoidHom.mk' (fun a => v a * w a) (fun a b => by
    rw [map_mul,map_mul,mul_assoc,← mul_assoc (v b),D.commute (hk b),mul_assoc,mul_assoc])
  refine ⟨g,hv.comp₂ hw (·*·),fun a => ?_,fun _ => rfl⟩
  change D.projW _ (v a * w a) = _
  rw [map_mul,D.projW_one.mpr (hk _),one_mul]

set_option maxHeartbeats 800000 in
theorem align [Finite I] [Finite P] (hP: IsPGroup p P)
    (hc: B.LocalControl F.down) (hf: IsLocallyConstant f)
    (he: ∀ a,D.projW _ (f a) = F.down a) :
    ∃ g: baseGroup K →* W P I Gal(K/ℚ),IsLocallyConstant g ∧
      (∀ a,D.projW _ (g a) = F.down a) ∧ Aligned B D F g:=by
  classical
  let x (s: Outside d):=if F.down (B.τ s) = 1 then 1 else f (B.τ s)
  have hx (s): D.projW _ (x s) = F.down (B.τ s):=by
    unfold x
    split
    · next h => rw [map_one,h]
    · exact he _
  let c (s) (t: Absolute):=D.turn F t⁻¹ (x s) * (f (conjugateN t (B.τ s)))⁻¹
  have hk (s t): c s t ∈ D.kernel _:=by
    refine D.ker_ratio ?_
    rw [he]
    exact D.turn_compat F _ _ (by rw [← conjugateN_mul,mul_inv_cancel,conjugateN_one,hx])
  have hs: {s | ∃ t,c s t ≠ 1}.Finite:=by
    apply (B.finite_bad hf).subset
    rintro s ⟨t,ht⟩ hu
    have hu' : f (B.τ s) = 1:=by simpa using hu 1
    have hx' : x s = 1:=by simp [x,hu']
    exact ht (by unfold c; rw [hx',hu,map_one,inv_one,one_mul])
  obtain ⟨v,hv,hv',hvs⟩:=D.prescribe_kernel B c hs hk
  obtain ⟨g,hg,hg',hgv⟩:=D.kernel_change hf hv hv'
  have e (a):=(hg' a).trans (he a)
  refine ⟨g,hg,e,fun s => ?_⟩
  have hr (t): g (conjugateN (placeRep K s t) (B.τ s)) =
      D.turn F (placeRep K s t)⁻¹ (x s):=by
    rw [hgv,hvs]
    exact inv_mul_cancel_right _ _
  have ha (t: Absolute): D.turn F t (g (conjugateN t (B.τ s))) = x s:=by
    by_cases h: SplitAt K s.val
    · have h' :=(h.orbit (B.off s.property) _ _).mp (placeRep_spec K s t)
      rw [D.turn_transport F e _ h'.symm,hr,← D.turn_mul,mul_inv_cancel,D.turn_one]
    · have h0: F.down (B.τ s) = 1:=(hc s).resolve_right (fun hh => h hh.choose)
      have h1: x s = 1:=if_pos h0
      rw [B.same_place (words_p_group hP _) hg (placeRep_spec K s t).symm
        (by rw [hr,h1,map_one]),map_one,h1]
  have h0: g (B.τ s) = x s:=by simpa only [conjugateN_one,D.turn_one] using ha 1
  exact ⟨fun h => h0.trans (if_pos h),fun t => (ha t).trans h0.symm⟩

end Layer
end PrimeLift

/- # A nonempty fold simultaneously annihilating finitely many words -/

namespace PrimeLift.Word

variable {P: Type} [Group P] [Finite P] {p: ℕ} [hp: Fact p.Prime]

theorem fold_zeros (hP: IsPGroup p P) (I H C: Type) [Finite I] [Finite H] [Group H] [Finite C] :
    ∃ n: ℕ,∀ g: C → W P (Fin n × I) H,∃ s: Finset (Fin n),
      s.Nonempty ∧ ∀ c,fold P I H s (g c) = 1:=by
  classical
  obtain ⟨k,hk⟩:=degree hP I H
  obtain ⟨n,hn⟩:=scalar_zero p k (C → W P I H)
  refine ⟨n,fun g => ?_⟩
  obtain ⟨s,hs,he⟩:=hn (fun s i => fold P I H s (g i))
  refine ⟨s,hs,fun i => ?_⟩
  let f (w: W P I H): ZMod p:=if w = 1 then 1 else 0
  have h:=he (fun c => f (c i)) (hk (g i) f)
  by_contra hn
  simpa [f,hn,fold_empty] using h

end PrimeLift.Word

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)

namespace Layer
variable {J: Type} (D: Layer p P Q)

theorem detect_kernel :
    ∃ S: Set (baseGroup K),S.Finite ∧ ∀ (J: Type) (u: baseGroup K →* words P J),
      IsLocallyConstant u → (∀ a,u a ∈ D.kernel J) →
      (∀ s,B.Quiet u s) → (∀ g ∈ S,u g = 1) → u = 1:=by
  obtain ⟨S,hS,hs⟩:=B.detect
  refine ⟨S,hS,fun J u hu hk hq he => ?_⟩
  have h (x: J → P) (a: baseGroup K): D.code (u a) x = 0:=by
    let c: baseGroup K →* Target p:=MonoidHom.mk'
      (fun a => Multiplicative.ofAdd (D.code (u a) x)) (fun a b => by
        rw [map_mul,D.code_mul (hk a) (hk b)]
        rfl)
    have ha (g: baseGroup K) (h: u g = 1): c g = 1:=by
      change Multiplicative.ofAdd (D.code (u g) x) = _
      rw [h]
      exact congrArg Multiplicative.ofAdd D.zero
    have hc: c = 1:=hs c (hu.comp fun w => Multiplicative.ofAdd (D.code w x))
      (fun s t => ha _ (hq _ _)) (fun g hg => ha _ (he _ hg))
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hc a)
  apply MonoidHom.ext
  intro a
  exact D.code_inj (hk a) (D.kernel _).one_mem (funext fun x => (h x a).trans D.zero.symm)

variable (F: RegularWords K Q I)
theorem aligned_error {f: baseGroup K →* W P I Gal(K/ℚ)} (hf: IsLocallyConstant f)
    (he: ∀ a,D.projW _ (f a) = F.down a) (ha: Aligned B D F f) (t: Absolute) :
    ∃ u: baseGroup K →* W P I Gal(K/ℚ),IsLocallyConstant u ∧ (∀ a,u a ∈ D.kernel _) ∧
      (∀ s,B.Quiet u s) ∧ ∀ a,u a = D.turn F t (f (conjugateN t a)) * (f a)⁻¹:=by
  let g:=(D.turn F t).toMonoidHom.comp (f.comp (conjugateN t))
  let w (a):=g a * (f a)⁻¹
  have hk (a): w a ∈ D.kernel _:=D.ker_ratio ((D.turn_compat F t a (he _)).trans (he a).symm)
  let u: baseGroup K →* W P I Gal(K/ℚ):=MonoidHom.mk' w (fun a b => by
    change g (a*b) * (f (a*b))⁻¹ = g a * (f a)⁻¹ * w b
    rw [map_mul,map_mul,mul_inv_rev,← mul_assoc,mul_assoc (g a),mul_assoc (g a),
      D.commute (hk b) (f a)⁻¹]
    exact (mul_assoc _ _ _).symm)
  refine ⟨u,((hf.comp_continuous (conjugateN_cont t)).comp (D.turn F t)).comp₂ hf
    (fun x y => x*y⁻¹),hk,fun s b => ?_,fun _ => rfl⟩
  have eq: D.turn F t (f (conjugateN t (conjugateN b (B.τ s)))) = f (conjugateN b (B.τ s)):=by
    apply (D.turn F b).injective
    rw [← D.turn_mul,← conjugateN_mul,(ha s).2,(ha s).2]
  exact (congrArg (· * (f (conjugateN b (B.τ s)))⁻¹) eq).trans (mul_inv_cancel _)

end Layer
end PrimeLift

/- # Pasting a crossed homomorphism from a section table and a restriction -/

namespace PrimeLift
open IntermediateField NumberField

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {P: Type} [Group P]
    {A: Gal(K/ℚ) →* MulAut P}

noncomputable abbrev repG (h: Gal(K/ℚ)):=(baseSection K).t h

@[simp] theorem repG_image (h: Gal(K/ℚ)): restrict K (repG (K:=K) h) = h:=
  (baseSection K).spec h

noncomputable def leftPart (K: FieldPart) [NumberField K] [IsGalois ℚ K]
    (a: Absolute): baseGroup K:=
  ⟨a*(repG (K:=K) (restrict K a))⁻¹,(base_iff _ _).mpr
    (by rw [map_mul,map_inv,repG_image,mul_inv_cancel])⟩

noncomputable def tableG (K: FieldPart) [NumberField K] [IsGalois ℚ K]
    (a b: Gal(K/ℚ)): baseGroup K:=
  ⟨repG (K:=K) a * repG (K:=K) b * (repG (K:=K) (a*b))⁻¹,
    (base_iff _ _).mpr (by rw [map_mul,map_mul,map_inv,repG_image,repG_image,repG_image,
      mul_inv_cancel])⟩

theorem leftPart_mul (K: FieldPart) [NumberField K] [IsGalois ℚ K] (a b: Absolute) :
    leftPart K (a*b) = leftPart K a *
      conjugateN (repG (K:=K) (restrict K a))⁻¹ (leftPart K b) *
      tableG K (restrict K a) (restrict K b):=by
  apply Subtype.ext
  simp only [leftPart,tableG,Subgroup.coe_mul,conjugateN_apply,map_mul]
  group

theorem paste_crossed (f: baseGroup K →* P) (hf: IsLocallyConstant f)
    (y: Gal(K/ℚ) → P)
    (hc: ∀ h: Gal(K/ℚ),∀ n: baseGroup K,
      y h * A h (f (conjugateN (repG (K:=K) h) n)) = f n * y h)
    (ht: ∀ a b,f (tableG K a b) * y (a*b) = y a * A a (y b)) :
    ∃ F: Crossed K A,F.down = f:=by
  have hi (h: Gal(K/ℚ)) (n: baseGroup K) :
      f (conjugateN (repG (K:=K) h)⁻¹ n) * y h = y h * A h (f n):=by
    rw [← hc,← conjugateN_mul,inv_mul_cancel,conjugateN_one]
  let u (a: Absolute):=f (leftPart K a) * y (restrict K a)
  have hl: IsLocallyConstant u:=
    (hf.comp_continuous (Continuous.subtype_mk (continuous_id.mul
      ((lc_restrict K).comp (fun h => (repG (K:=K) h)⁻¹)).continuous) _)).comp₂
      ((lc_restrict K).comp y) (·*·)
  have hm (a b): u (a*b) = u a * A (restrict K a) (u b):=by
    unfold u
    rw [leftPart_mul,map_mul f,map_mul f,map_mul (restrict K),mul_assoc,ht,← mul_assoc,
      mul_assoc (f _),hi,map_mul (A _)]
    simp only [mul_assoc]
  let F: Crossed K A:=⟨u,hl,hm⟩
  have hy: y 1 = 1:=by
    have h: f (leftPart K 1) * y (restrict K 1) = 1:=F.one
    have he: leftPart K 1 = 1:=Subtype.ext (by simp [leftPart,repG,(baseSection K).one])
    simpa only [he,map_one,one_mul] using h
  refine ⟨F,MonoidHom.ext fun n => ?_⟩
  have he: leftPart K n.val = n:=Subtype.ext (by
    simp [leftPart,(base_iff _ _).mp n.property,repG,(baseSection K).one])
  change f (leftPart K n.val) * y (restrict K n.val) = f n
  rw [he,(base_iff _ _).mp n.property,hy,mul_one]

end PrimeLift

/- # Descending over the finite base by eliminating two finite lists of errors -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)
namespace Layer
variable (D: Layer p P Q) (F: RegularWords K Q I)

def Guarded {J: Type} (g: baseGroup K →* words P J): Prop:=
  ∀ s: Outside d,g (B.τ s) = 1 ∨ ∃ hs: SplitAt K s.val,
    D.projW _ (g hs.frob) ∈ Subgroup.zpowers (D.projW _ (g (B.τ s)))

def Almost: Prop:=∀ (I: Type) [Finite I],∃ G: RegularWords K P I,
    Function.Surjective ((D.projW _).comp G.down) ∧ Guarded B D G.down

theorem guarded_fold [DecidableEq L] {f: baseGroup K →* W P (L × I) Gal(K/ℚ)}
    (hg: Guarded B D f) (r: Finset L) :
    Guarded B D ((fold P I Gal(K/ℚ) r).comp f):=by
  intro s
  rcases hg s with h|⟨hs,hh⟩
  · exact Or.inl (by rw [MonoidHom.comp_apply,h,map_one])
  obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp hh
  right
  refine ⟨hs,Subgroup.mem_zpowers_iff.mpr ⟨n,?_⟩⟩
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← fold_push,← fold_push,← map_zpow,hn]

theorem fold_kernel [DecidableEq L] {s: Finset L} {w: W P (L × I) Gal(K/ℚ)}
    (h: w ∈ D.kernel _): fold P I Gal(K/ℚ) s w ∈ D.kernel _:=by
  apply D.projW_one.mp
  rw [← fold_push,D.projW_one.mpr h,map_one]

set_option maxHeartbeats 1200000 in
theorem descend [Finite P] (hP: IsPGroup p P) (h: OnBase B D): Almost B D:=by
  classical
  intro I _
  let H:=Gal(K/ℚ)
  obtain ⟨S,hS,hd⟩:=D.detect_kernel B
  let: Finite S:=hS
  obtain ⟨n,hn⟩:=fold_zeros hP I H ((H × S) ⊕ (H × H))
  obtain ⟨F,f,hF,hc,hf,he⟩:=h (Fin n × I)
  obtain ⟨u,hu,he',ha⟩:=D.align B F hP hc hf he
  have hg: Guarded B D u:=by
    intro s
    rcases hc s with h|⟨hs,hh⟩
    · exact Or.inl ((ha s).1 h)
    · exact Or.inr ⟨hs,by rw [he',he']; exact hh⟩
  choose v hv hvk hvq hve using fun t: H => D.aligned_error B F hu he' ha (repG (K:=K) t)
  let y (a: H):=D.secW (F.val (repG (K:=K) a))
  let A:=action P (Fin n × I) H
  let z (a b: H):=(u (tableG K a b) * y (a*b)) * (y a * A a (y b))⁻¹
  obtain ⟨s,hne,hs⟩:=hn (Sum.elim (fun i => v i.1 i.2.val) (fun j => z j.1 j.2))
  let r:=fold P I H s
  have h0 (t: H): r.comp (v t) = 1:=by
    apply hd _ _ ((hv t).comp r) (fun a => D.fold_kernel (s:=s) (hvk t a))
    · intro q a
      rw [MonoidHom.comp_apply,hvq _ _ _,map_one]
    · exact fun g h => hs (Sum.inl (t,⟨g,h⟩))
  have h1 (t: H) (a: baseGroup K) :
      r (y t) * action P I H t ((r.comp u) (conjugateN (repG (K:=K) t) a)) =
        r (u a) * r (y t):=by
    have hh: r (v t a) = 1:=DFunLike.congr_fun (h0 t) a
    rw [hve,D.turn_eq F _ (D.secW_eq _),repG_image,map_mul,map_inv,map_mul,map_inv,
      map_mul,fold_action,mul_inv_eq_one] at hh
    exact mul_inv_eq_iff_eq_mul.mp hh
  have h2 (a b: H): r (u (tableG K a b)) * r (y (a*b)) =
      r (y a) * action P I H a (r (y b)):=by
    have hh: r (z a b) = 1:=hs (Sum.inr (a,b))
    unfold z A at hh
    rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,fold_action] at hh
    exact hh
  obtain ⟨G,hG⟩:=paste_crossed (A:=action P I H) (r.comp u) (hu.comp r)
    (fun a => r (y a)) h1 h2
  refine ⟨G,?_,by rw [hG]; exact D.guarded_fold B hg s⟩
  rw [hG]
  intro x
  obtain ⟨w,rfl⟩:=fold_surj Q I H hne x
  obtain ⟨a,rfl⟩:=hF w
  refine ⟨a,?_⟩
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← he',fold_push]

end Layer
end PrimeLift

/- # Simultaneous vanishing of all the weighted Frobenius pairings -/

namespace PrimeLift.Word
variable {P: Type} [Group P] [Finite P] {p: ℕ} [hp: Fact p.Prime]

theorem zero_pairings (hP: IsPGroup p P) (I H: Type) [Finite I] [Finite H] [Group H] :
    ∃ n: ℕ,∀ (J: Type) [Fintype J] (w: J → ZMod p)
      (a b: J → W P (Fin n × I) H),
      ∃ s: Finset (Fin n),s.Nonempty ∧
        ∀ u v: W P I H → ZMod p,u 1 = 0 →
          (∑ i,w i * u (fold P I H s (a i)) * v (fold P I H s (b i))) = 0:=by
  classical
  obtain ⟨k,hk⟩:=degree hP I H
  let U:=W P I H → ZMod p
  obtain ⟨n,hn⟩:=scalar_zero p (k+k) (U → U → ZMod p)
  refine ⟨n,?_⟩
  intro J _ w a b
  let c (s: Finset (Fin n)) (u v: U):=
    ∑ i,w i * u (fold P I H s (a i)) * v (fold P I H s (b i))
  obtain ⟨s,hs,he⟩:=hn c
  refine ⟨s,hs,fun u v hu => ?_⟩
  have hl: Low (k+k) ((fun f: U → U → ZMod p => f u v) ∘ c):=by
    apply Low.sum (s:=Finset.univ)
      (u:=fun i t => w i * u (fold P I H t (a i)) * v (fold P I H t (b i)))
    intro i _
    have h1:=hk (a i) (fun x => w i * u x)
    exact h1.mul (hk (b i) v)
  exact (he _ hl).trans (by simp [c,hu,fold_empty])

end PrimeLift.Word

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)

theorem factor_hom {A T G: Type} [Group A] [Group G] [Group T] {f: G →* A}
    (hf: Function.Surjective f) {g: G →* T} (hg: f.ker ≤ g.ker) :
    ∃ φ: A →* T,∀ a,φ (f a) = g a:=by
  obtain ⟨r,hr⟩:=hf.hasRightInverse
  exact ⟨f.liftOfRightInverseAux r hr g hg,f.liftOfRightInverseAux_comp_apply r hr g hg⟩

namespace Layer
variable (D: Layer p P Q) {J: Type} [Fintype J] {e: ℕ} (M: Selection K d e J)

theorem allows_preserved [Finite P] [Finite I] [Finite Q] [Nontrivial Q]
    (hP: IsPGroup p P) (hQ: IsPGroup p Q)
    {u v: baseGroup K →* words P I} (hu: Function.Surjective ((D.projW _).comp u))
    (he: ∀ g,D.projW _ (v g) = D.projW _ (u g))
    (hq: ∀ s: Outside d,e < s.val.val → B.Quiet u s)
    {w f: J → ZMod p}
    (ht: ∀ a: words P I → ZMod p,(∑ i,w i * f i * a (u (B.τ (M.pick i)))) = 0) :
    M.Allows B w f v:=by
  intro χ _ hk
  have hv: Function.Surjective ((D.projW _).comp v):=by
    rw [show (D.projW _).comp v = (D.projW _).comp u from MonoidHom.ext he]
    exact hu
  obtain ⟨φ,hφ⟩:=factor_hom (full_of_push hP hQ D.π D.onto hv) hk
  obtain ⟨ψ,hψ⟩:=factor_hom (D.projW_surj I) (characters_kill hQ D.π D.onto φ)
  have h (a): φ (u a) = χ a:=by rw [← hψ,← he,hψ,hφ]
  constructor
  · intro s hs t
    rw [← h,hq _ hs _,map_one]
  · simp_rw [← h]
    exact ht (fun x => (φ x).toAdd)

end Layer
end PrimeLift

/- # The central module in an equivariant word quotient -/

namespace PrimeLift.Layer
open Word

variable {p: ℕ} [hp: Fact p.Prime] {P Q I J H: Type} [Group P] [Group Q] [Group H]
  (D: Layer p P Q)

instance (priority := 2000) commKernel (J: Type): CommGroup (D.kernel J):=
  { (inferInstance: Group (D.kernel J)) with
    mul_comm:=fun a b => Subtype.ext (D.commute a.property b.val) }


theorem act_kernel (h: H) {x: W P I H} (hx: x ∈ D.kernel _) :
    action P I H h x ∈ D.kernel _:=by
  apply D.projW_one.mp
  rw [push_action,D.projW_one.mpr hx,map_one]

def liftOrbit (I: Type) (h: H): MulAut (D.kernel (I × H)) where
  toFun x:=⟨action P I H h x.val,D.act_kernel h x.property⟩
  invFun x:=⟨action P I H h⁻¹ x.val,D.act_kernel h⁻¹ x.property⟩
  left_inv x:=Subtype.ext (show action P I H h⁻¹ (action P I H h x.val) = x.val by
    rw [map_inv,MulAut.inv_apply_self])
  right_inv x:=Subtype.ext (show action P I H h (action P I H h⁻¹ x.val) = x.val by
    rw [map_inv,MulAut.apply_inv_self])
  map_mul' x y:=Subtype.ext (map_mul (action P I H h) x.val y.val)

def kernelAction (I H: Type) [Group H]: H →* MulAut (D.kernel (I × H)):=
  MonoidHom.mk' (D.liftOrbit I) fun a b => MulEquiv.ext fun x =>
    Subtype.ext (show action P I H (a*b) x.val = action P I H a (action P I H b x.val) by
      rw [map_mul,MulAut.mul_apply])

def centerMap (K: FieldPart) (I: Type) :
    CentralMap (K:=K) (C:=↥(D.kernel (I × Gal(K/ℚ)))) (action P I Gal(K/ℚ)) (D.kernelAction I Gal(K/ℚ)) where
  ι:=(D.kernel _).subtype
  central x y:=D.commute x.property y
  equiv _ _:=rfl

open TameUnits

theorem coordinate_lines [Fintype (J → P)] :
    ∃ l: (J → P) → Target p →* D.kernel J,∀ a: D.kernel J,
      (∏ x,l x (Multiplicative.ofAdd (D.code a.val x))) = a:=by
  classical
  obtain ⟨g,hg,ha,hr⟩:=D.retract J
  let r: Multiplicative ((J → P) → ZMod p) →* D.kernel J:=
    MonoidHom.mk' (fun a => ⟨g a.toAdd,hg _⟩) (fun a b => Subtype.ext (ha _ _))
  let s (x: J → P): Target p →* Multiplicative ((J → P) → ZMod p):=
    MonoidHom.mk' (fun z => Multiplicative.ofAdd (Pi.single (M:=fun _ => ZMod p) x z.toAdd)) (fun a b => by
      apply Multiplicative.toAdd.injective
      change Pi.single (M:=fun _ => ZMod p) x (a.toAdd + b.toAdd) = Pi.single (M:=fun _ => ZMod p) x a.toAdd + Pi.single (M:=fun _ => ZMod p) x b.toAdd
      rw [Pi.single_add])
  refine ⟨fun x => r.comp (s x),fun a => ?_⟩
  simp only [MonoidHom.comp_apply]
  rw [← map_prod r]
  have eq: (∏ x,s x (Multiplicative.ofAdd (D.code a.val x))) =
      Multiplicative.ofAdd (D.code a.val):=by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    change (∑ x,Pi.single (M:=fun _ => ZMod p) x (D.code a.val x)) = D.code a.val
    ext y
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact Subtype.ext (hr a.val a.property)

end PrimeLift.Layer

/- # Changing one coordinate at all selected primes at once -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)
namespace Layer
variable {J: Type} [Fintype J] {e: ℕ} (M: Selection K d e J)
    (D: Layer p P Q) (F: RegularWords K P I)

def Away: Prop:=∀ s: Outside d,s ∉ Set.range M.pick → B.CyclicAt F.down s

theorem adjust_coordinate [IsTotallyComplex K] [Finite P] [Finite I]
    (A: Frame B.primitive (sites K e)) {w f: J → ZMod p}
    (hw: M.Weights B A w) (hc: M.Allows B w f F.down) (ho: Away B M F)
    (l: Target p →* D.kernel (I × Gal(K/ℚ))) :
    ∃ G: RegularWords K P I,Away B M G ∧
      (∀ a,D.projW _ (G.down a) = D.projW _ (F.down a)) ∧
      (∀ j,G.down (B.τ (M.pick j)) = F.down (B.τ (M.pick j))) ∧
      ∀ j,G.down (M.split j).frob =
        F.down (M.split j).frob * (l (Multiplicative.ofAdd (f j))).val:=by
  let T:=D.centerMap K I
  obtain ⟨k,_,hq⟩:=B.bound F.down_lc F.invariant
  have he: e ≤ max e k:=le_max_left _ _
  obtain ⟨χ,hχ⟩:=M.adjustment B F.down_lc F.invariant he A hw hc
  let G:=T.changeBy F l χ hχ.lc
  refine ⟨G,?_,?_,fun j => T.quiet F B l χ hχ.lc (hχ.quiet ((M.bound j).trans he)),?_⟩
  · intro s hs
    by_cases h: B.Quiet χ s
    · have eq: G.down (B.τ s) = F.down (B.τ s):=T.quiet F B l χ hχ.lc h
      by_cases h1: s.val.val ≤ max e k
      · rcases ho s hs with h0|⟨hσ,h0⟩
        · exact Or.inl (eq.trans h0)
        · right
          refine ⟨hσ,?_⟩
          have hy: G.down hσ.frob = F.down hσ.frob:=T.off F l χ hχ.lc hσ
            (fun t => hχ.off s h1 t fun i h => (hs ⟨i,h.symm⟩).elim)
          erw [eq,hy]
          exact h0
      · have hk:=lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge h1)
        exact Or.inl (eq.trans ((B.quiet_at F.invariant).mp (hq _ hk)))
    · exact T.pulse_cyclic F B l χ hχ.lc (hχ.new _ h).2
  · intro a
    let y:=(Crossed.transfer (D.kernelAction I Gal(K/ℚ)) l χ hχ.lc).down a
    change D.projW _ (F.down a * y.val) = _
    rw [map_mul,D.projW_one.mpr y.property,mul_one]
  · intro j
    have ht (t: Absolute) (h: restrict K t ≠ 1) :
        χ (conjugateN t (M.split j).frob) = 1:=
      Ground.killed_at (s:=M.pick j) (M.split j) t
        (hχ.off _ ((M.bound j).trans he) t fun _ _ => h)
    have h0: χ (M.split j).frob = Multiplicative.ofAdd (f j):=
      Multiplicative.toAdd.injective (hχ.prescribed j)
    change F.down _ * ((Crossed.transfer (D.kernelAction I Gal(K/ℚ)) l χ hχ.lc).down
      (M.split j).frob).val = _
    rw [Crossed.transfer_identity _ _ _ _ ht,h0]

end Layer
end PrimeLift

/- # Preserving every old constraint through successive central corrections -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)
namespace Layer
variable {J: Type} [Fintype J] {e: ℕ} (M: Selection K d e J)
    (D: Layer p P Q) (F: RegularWords K P I)

set_option maxHeartbeats 1000000 in
theorem adjust_all [IsTotallyComplex K] [Finite P] [Finite I] [Finite Q] [Nontrivial Q]
    (hP: IsPGroup p P) (hQ: IsPGroup p Q)
    (A: Frame B.primitive (sites K e)) {w: J → ZMod p}
    (hw: M.Weights B A w) (ho: Away B M F)
    (hf: Function.Surjective ((D.projW _).comp F.down))
    (hq: ∀ s: Outside d,e < s.val.val → B.Quiet F.down s)
    (a: J → D.kernel (I × Gal(K/ℚ)))
    (ht: ∀ (x: I × Gal(K/ℚ) → P) (b: W P I Gal(K/ℚ) → ZMod p),
      (∑ j,w j * D.code (a j).val x * b (F.down (B.τ (M.pick j)))) = 0) :
    ∃ G: RegularWords K P I,Away B M G ∧
      (∀ g,D.projW _ (G.down g) = D.projW _ (F.down g)) ∧
      (∀ j,G.down (B.τ (M.pick j)) = F.down (B.τ (M.pick j))) ∧
      ∀ j,G.down (M.split j).frob = F.down (M.split j).frob * (a j).val:=by
  classical
  let X:=I × Gal(K/ℚ) → P
  let: Fintype X:=Fintype.ofFinite _
  obtain ⟨l,hl⟩:=D.coordinate_lines (J:=I × Gal(K/ℚ))
  let c (j: J) (x: X):=l x (Multiplicative.ofAdd (D.code (a j).val x))
  have step (s: Finset X): ∃ G: RegularWords K P I,Away B M G ∧
      (∀ g,D.projW _ (G.down g) = D.projW _ (F.down g)) ∧
      (∀ j,G.down (B.τ (M.pick j)) = F.down (B.τ (M.pick j))) ∧
      ∀ j,G.down (M.split j).frob = F.down (M.split j).frob * (∏ x ∈ s,c j x).val:=by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨F,ho,fun _ => rfl,fun _ => rfl,fun _ => by simp⟩
    | @insert x s hx ih =>
      obtain ⟨G,hG,he,hi,hs⟩:=ih
      have hc: M.Allows B w (fun j => D.code (a j).val x) G.down:=
        D.allows_preserved B M hP hQ hf he hq (ht x)
      obtain ⟨T,hT,h1,h2,h3⟩:=D.adjust_coordinate B M G A hw hc hG (l x)
      refine ⟨T,hT,fun g => (h1 g).trans (he g),fun j => (h2 j).trans (hi j),fun j => ?_⟩
      rw [h3,hs,Finset.prod_insert hx,mul_comm (c j x),Subgroup.coe_mul,mul_assoc]
  obtain ⟨G,hG,he,hi,hs⟩:=step Finset.univ
  refine ⟨G,hG,he,hi,fun j => ?_⟩
  rw [hs,show (∏ x,c j x) = a j from hl _]

end Layer
end PrimeLift

/- # Turning the lifted decomposition images into cyclic images -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)
namespace Layer
variable {J: Type} [Fintype J] {e: ℕ} (M: Selection K d e J)
    (D: Layer p P Q) (F: RegularWords K P I)

theorem marking (hg: Guarded B D F.down) :
    ∃ (e: ℕ) (J: Type) (_: Fintype J) (M: Selection K d e J)
      (a: J → W P I Gal(K/ℚ)) (r: J → ℤ),
      (∀ j,a j ∈ D.kernel _) ∧
      (∀ j,F.down (M.split j).frob * a j = (F.down (B.τ (M.pick j))) ^ r j) ∧
      ∀ s: Outside d,s ∉ Set.range M.pick → B.Quiet F.down s:=by
  classical
  let S:={s | ¬ B.Quiet F.down s}
  have hS: S.Finite:=B.finite_bad F.down_lc
  have h (i: S): ∃ hs: SplitAt K i.val.val,D.projW _ (F.down hs.frob) ∈
      Subgroup.zpowers (D.projW _ (F.down (B.τ i.val))):=
    (hg i.val).resolve_left (fun he => i.property ((B.quiet_at F.invariant).mpr he))
  choose hs ht using h
  choose r hr using fun i => Subgroup.mem_zpowers_iff.mp (ht i)
  obtain ⟨e,he,hq⟩:=B.bound F.down_lc F.invariant
  let M: Selection K d e S:=
    ⟨he,Subtype.val,Subtype.val_injective,fun i => le_of_not_gt (fun hi =>
      i.property (hq i.val hi)),hs⟩
  let a (i: S):=(F.down (hs i).frob)⁻¹ * (F.down (B.τ i.val)) ^ r i
  refine ⟨e,S,hS.fintype,M,a,r,fun i => ?_,fun i => mul_inv_cancel_left _ _,fun s h => ?_⟩
  · apply D.projW_one.mp
    unfold a
    rw [map_mul,map_inv,map_zpow,hr,inv_mul_cancel]
  · exact by_contra fun hn => h ⟨⟨s,hn⟩,rfl⟩

set_option maxHeartbeats 1500000 in
theorem final_fold [IsTotallyComplex K] [Finite P] [Finite Q] [Nontrivial Q]
    (hP: IsPGroup p P) (hQ: IsPGroup p Q) (ha: Almost B D): B.AllRanks P:=by
  classical
  intro I _
  let H:=Gal(K/ℚ)
  obtain ⟨n,hn⟩:=zero_pairings hP I H
  obtain ⟨F,hF,hg⟩:=ha (Fin n × I)
  obtain ⟨e,J,hJ,M,a,r,hk,he,hq⟩:=D.marking B F hg
  obtain ⟨A⟩:=(B.frame B.primitive).extend (sites_mono M.le)
  obtain ⟨w,_,hw⟩:=M.weights B A
  let b (j):=F.down (B.τ (M.pick j))
  obtain ⟨s,hne,hs⟩:=hn J w a b
  let u:=fold P I H s
  let G: RegularWords K P I:=F.compose u (fold_action s)
  let z (j): D.kernel (I × H):=⟨u (a j),D.fold_kernel (s:=s) (hk j)⟩
  have ho (q) (hh: q ∉ Set.range M.pick): B.Quiet G.down q:=by
    intro t
    change u (F.down _) = _
    rw [hq q hh t,map_one]
  have ho' : Away B M G:=fun q hh => Or.inl ((B.quiet_at G.invariant).mp (ho q hh))
  have hb (q: Outside d) (ht: e < q.val.val): B.Quiet G.down q:=ho q (by
    rintro ⟨j,rfl⟩
    exact ht.not_ge (M.bound j))
  have hG: Function.Surjective ((D.projW _).comp G.down):=by
    have hu:=(fold_surj P I H hne).comp (full_of_push hP hQ D.π D.onto hF)
    exact (D.projW_surj _).comp hu
  obtain ⟨T,hT,hT',hi,hy⟩:=D.adjust_all B M G hP hQ A hw ho' hG hb z
    (fun x v => hs (fun y => D.code y x) v D.zero)
  refine ⟨T,full_of_push hP hQ D.π D.onto ?_,fun q => ?_⟩
  · exact (show (D.projW _).comp T.down = (D.projW _).comp G.down from
      MonoidHom.ext hT').symm ▸ hG
  · by_cases h: q ∈ Set.range M.pick
    · obtain ⟨j,rfl⟩:=h
      refine Or.inr ⟨M.split j,Subgroup.mem_zpowers_iff.mpr ⟨r j,?_⟩⟩
      rw [hi,hy]
      change (u (F.down _)) ^ r j = u (F.down _) * u (a j)
      rw [← map_mul,he,map_zpow]
    · exact hT q h

end Layer
end PrimeLift

/- # The induction on a finite p-group with a regular action on the words -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)

theorem central_layer (Z: Subgroup P) [Z.Normal]
    (hZ: Z ≤ Subgroup.center P) (hz: Nat.card Z = p) :
    Nonempty (Layer p P (P ⧸ Z)):=by
  classical
  let e: Z ≃* Cycle p:=mulEquivOfPrimeCardEq hz (cycle_card p)
  let π:=QuotientGroup.mk' Z
  let z (a: P): ZMod p:=if h: a ∈ Z then (e ⟨a,h⟩).toAdd else 0
  have ker (a: P) (ha: π a = 1): a ∈ Z:=(QuotientGroup.eq_one_iff _).mp ha
  refine ⟨⟨π,QuotientGroup.mk'_surjective Z,z,?_,?_,?_,?_⟩⟩
  · have he: e 1 = 1:=map_one _
    exact (dif_pos (show (1: P) ∈ Z from Z.one_mem)).trans (congrArg Multiplicative.toAdd he)
  · intro a b ha hb
    have hx:=ker a ha
    have hy:=ker b hb
    unfold z
    rw [dif_pos hx,dif_pos hy,dif_pos (Z.mul_mem hx hy)]
    change (e ((⟨a,hx⟩: Z) * ⟨b,hy⟩)).toAdd = _
    rw [map_mul]; rfl
  · intro a b ha hb h
    unfold z at h
    rw [dif_pos (ker a ha),dif_pos (ker b hb)] at h
    exact congrArg Subtype.val (e.injective (Multiplicative.toAdd.injective h))
  · intro a b ha
    exact (Subgroup.mem_center_iff.mp (hZ (ker a ha)) b).symm

namespace Ground

theorem base_ranks [Finite P] [IsTotallyComplex K] [Subsingleton Q] (D: Layer p P Q) :
    B.AllRanks P:=by
  intro I _
  have hk (w: W P I Gal(K/ℚ)): w ∈ D.kernel _:=
    D.projW_one.mp (Subsingleton.elim _ _)
  let: CommGroup (W P I Gal(K/ℚ)):=
    { (inferInstance: Group (W P I Gal(K/ℚ))) with
      mul_comm:=fun a b => D.commute (hk a) b }
  exact B.elementary (action P I Gal(K/ℚ)) fun w => D.exponent (hk w)

end Ground
end PrimeLift

/- # Evaluation at a generating tuple carrying any prescribed finite action -/

namespace PrimeLift
open NumberField IntermediateField TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)

theorem Word.evaluation (A: Q →* MulAut P) :
    ∃ f: W P P Q →* P,Function.Surjective f ∧
      ∀ a w,f (action P P Q a w) = A a (f w):=by
  let x (i: P × Q):=A i.2 i.1
  refine ⟨value x,fun a => ⟨letter P (a,1),by rw [value_letter]; simp [x]⟩,fun a w => ?_⟩
  have h: (value x).comp (action P P Q a).toMonoidHom =
      (A a).toMonoidHom.comp (value x):=by
    apply Word.ext
    intro i
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,action_letter,value_letter,x,
      map_mul,MulAut.mul_apply]
  exact DFunLike.congr_fun h w

end PrimeLift

/- # Bounded pullbacks of central factor sets -/

namespace ArithmeticInput
open NumberField IntermediateField
def Bounded (K: IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [IsGalois ℚ K]
    (p m: ℕ): Prop:=
  let Ω:=AlgebraicClosure ℚ
  let Γ:=Gal(Ω/ℚ)
  let N:=K.fixingSubgroup
  letI: ∀ q: Nat.Primes,Fact q.val.Prime:=fun q => ⟨q.property⟩
  ∀ h: ∀ q: Nat.Primes,Nonempty (𝓞 Ω →+* AlgebraicClosure (ZMod q.val)),
  let v:=fun q => (h q).some
  ∀ l: ∀ q: Nat.Primes,∃ t: Γ,∀ a: 𝓞 Ω,v q (t • a) = v q a ^ q.val,
  let σ:=fun q => (l q).choose
  let I (q: Nat.Primes) (t: Γ):=∀ a: 𝓞 Ω,v q (t • a) = v q a
  ∀ (R Q: Type) [Group R] [Group Q] [Finite R] [Finite Q] (π: R →* Q) (z: R → ZMod p),
  (∀ x: R,x^m = 1) → Function.Surjective π → z 1 = 0 →
  (∀ x y,π x = 1 → π y = 1 → z (x*y) = z x + z y) →
  (∀ x y,π x = 1 → π y = 1 → z x = z y → x = y) →
  (∀ x y,π x = 1 → x*y = y*x) →
  ∀ d: ℕ,∃ S: Set (N × N → ZMod p),S.Finite ∧
  ∀ u: N →* Q,IsLocallyConstant u →
  (∀ q: Nat.Primes,d < q.val → (∀ a,I q a → a ∈ N) ∧
    ((∀ t: Γ,∀ g: N,I q (t*g.val*t⁻¹) → u g = 1) ∨
      ∀ t: Γ,∃ x: Q,∀ (g: N) (a: Γ) (n: ℕ),
        I q a → g.val = t⁻¹*(a*σ q^n)*t → u g ∈ Subgroup.zpowers x)) →
  ∀ f: N → R,IsLocallyConstant f → (∀ a,π (f a) = u a) →
    ∃ c ∈ S,∃ b: N → ZMod p,IsLocallyConstant b ∧
      ∀ x y,z (f x * f y * (f (x*y))⁻¹) - c (x,y) = b x + b y - b (x*y)

end ArithmeticInput

/- # Deducing the split lifting assertion from boundedness -/
namespace PrimeLift
open NumberField IntermediateField InverseGalois TameUnits Word

variable {K: FieldPart} [NumberField K] [IsGalois ℚ K] {p d: ℕ} [hp: Fact p.Prime]
    {P Q I L: Type} [Group P] [Group Q] (B: Ground K p d)

namespace Layer
variable (D: Layer p P Q)

theorem from_bounded [Finite P] [Finite Q] {m: ℕ}
    (hb: ArithmeticInput.Bounded K p m) (hm: ∀ x: P,x ^ m = 1) (d: ℕ) :
    ∃ S: Set (Defect p (baseGroup K)),S.Finite ∧ ∀ u: baseGroup K →* Q,IsLocallyConstant u →
      (∀ q: Nat.Primes,d < q.val → CyclicSafe u q) → D.relClass u ∈ S:=by
  obtain ⟨S,hS,hs⟩:=hb exists_residue lift_frobenius P Q D.π D.z hm D.onto
    D.zero D.add D.inj D.central d
  let φ:=QuotientAddGroup.mk' (boundaries p (baseGroup K))
  refine ⟨φ '' S,hS.image φ,fun u hu h => ?_⟩
  obtain ⟨c,hc,b,hb,he⟩:=hs u hu (fun q hq =>
    ⟨(h q hq).1,(h q hq).2.imp (fun hh t x hx => by
      have e:=hh _ hx
      rw [map_mul,map_mul,map_inv,mul_inv_eq_one,mul_eq_left] at e
      exact ((baseSection K).induce_left u x).symm.trans (congrFun (congrArg SemidirectProduct.left e) 1))
      (fun h => h)⟩) (D.sec ∘ u) (hu.comp D.sec) (fun _ => D.sec_spec _)
  refine ⟨c,hc,Eq.symm (sub_eq_zero.mp ?_)⟩
  unfold relClass obstruction
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨b,hb,he⟩

set_option maxHeartbeats 800000 in
theorem input_onBase [Finite P] [Finite Q] [IsTotallyComplex K]
    {m: ℕ} [NeZero m] [HasEnoughRootsOfUnity K m] (hb: ArithmeticInput.Bounded K p m) (hm: ∀ a: P,a ^ m = 1)
    (hP: IsPGroup p P) (hQ: IsPGroup p Q) (ih: B.AllRanks Q): OnBase B D:=by
  classical
  intro I _
  obtain ⟨S,hs,hS⟩:=D.from_bounded hb hm d
  let: Finite S:=hs
  let H:=Gal(K/ℚ)
  obtain ⟨k,hk⟩:=degree hP I H
  obtain ⟨n,hn⟩:=common_zero p k ((I × H → P) → S)
  obtain ⟨F,hF,hc⟩:=ih (Fin n × I)
  let f: baseGroup K → W P (Fin n × I) H:=D.secW ∘ F.down
  have hf: IsLocallyConstant f:=F.down_lc.comp D.secW
  have he (a): D.projW _ (f a) = F.down a:=D.secW_eq _
  let c (t: Finset (Fin n)) (x: I × H → P): S:=
    ⟨_,D.class_mem B hQ hS F hc f hf he t x⟩
  obtain ⟨s,hne,h⟩:=hn c
  let r:=fold P I H s
  let u:=fold Q I H s
  let G: RegularWords K Q I:=F.compose u (fold_action s)
  have he' (a): D.projW _ (r (f a)) = G.down a:=by
    rw [show G.down a = u (F.down a) from rfl,← he,fold_push]
  have hz (x: I × H → P): obstruction D.z (fun a => (r (f a)).val x) = 0:=by
    have h0:=h killed (fun c => (c x).val) (fun t ht => D.diff_fold hk f x ht)
    have eq: (fun a => (fold P I H (∅ : Finset (Fin n)) (f a)).val x) =
        (fun _ => (1: P)):=funext fun a => by rw [fold_empty]; rfl
    exact h0.trans ((congrArg (obstruction D.z) eq).trans (obstruction_trivial D.zero))
  obtain ⟨g,hg,heq⟩:=D.correct _ (hf.comp r) (D.projW_err (u:=G.down) he') hz
  exact ⟨G,g,(fold_surj Q I H hne).comp hF,fun q => (hc q).project u,
    hg,fun a => (D.projW_eq.mpr (heq a)).trans (he' a)⟩

end Layer

namespace Ground
variable [IsTotallyComplex K] {m: ℕ} [NeZero m] [HasEnoughRootsOfUnity K m]

theorem input_all (hb: ArithmeticInput.Bounded K p m) (P: Type) [Group P] [Finite P] (hP: IsPGroup p P)
    (hm: ∀ a: P,a ^ m = 1): B.AllRanks P:=by
  cases subsingleton_or_nontrivial P with
  | inl h =>
    intro I _
    exact ⟨Crossed.zero K (action P I Gal(K/ℚ)),fun _ => ⟨1,Subsingleton.elim _ _⟩,fun _ => Or.inl rfl⟩
  | inr h =>
    obtain ⟨Z,hZ,hz⟩:=central_prime hP
    let: Z.Normal:=normal_central hZ
    obtain ⟨D⟩:=central_layer Z hZ hz
    cases subsingleton_or_nontrivial (P ⧸ Z) with
    | inl h0 => exact B.base_ranks D
    | inr h0 =>
      have hQ:=hP.to_quotient Z
      have hm' (a: P ⧸ Z): a ^ m = 1:=by
        obtain ⟨a,rfl⟩:=QuotientGroup.mk'_surjective Z a
        rw [← map_pow,hm,map_one]
      have ih:=input_all hb (P ⧸ Z) hQ hm'
      exact D.final_fold B hP hQ (D.descend B hP (D.input_onBase B hb hm hP hQ ih))
termination_by Nat.card P
decreasing_by exact smaller Z hz

end Ground

theorem Ground.input_any [IsTotallyComplex K] {m: ℕ} [NeZero m] [HasEnoughRootsOfUnity K m]
    [Finite P] (hb: ArithmeticInput.Bounded K p m) (hP: IsPGroup p P) (hm: ∀ a: P,a ^ m = 1)
    (A: Gal(K/ℚ) →* MulAut P) :
    ∃ G: Crossed K A,Function.Surjective G.down ∧ B.LocalControl G.down:=by
  obtain ⟨F,hF,hc⟩:=B.input_all hb P hP hm P
  obtain ⟨f,hf,he⟩:=Word.evaluation A
  exact ⟨F.compose f he,hf.comp hF,fun s => (hc s).project f⟩

theorem solve_input (K: FieldPart) [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] (p m: ℕ) [Fact p.Prime] [NeZero m]
    [HasEnoughRootsOfUnity K p] [HasEnoughRootsOfUnity K m]
    (hb: ArithmeticInput.Bounded K p m)
    (P: Type) [Group P] [Finite P] (hP: IsPGroup p P) (hm: ∀ x: P,x^m = 1)
    (A: Gal(K/ℚ) →* MulAut P): IsRealizable ℚ (SemidirectProduct P Gal(K/ℚ) A):=by
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K p
  obtain ⟨d,⟨B⟩⟩:=ground hζ
  obtain ⟨F,hF,_⟩:=B.input_any hb hP hm A
  exact by_quotient F.total F.total_lc (F.total_surj hF)

end PrimeLift

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H1_R1.H2 := PrimeLift.solve_input
