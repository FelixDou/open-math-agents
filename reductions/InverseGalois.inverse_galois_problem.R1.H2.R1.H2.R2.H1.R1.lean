import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2

-- Credit: @FelixDou

/- Solvable inverse Galois. Separate the supply of characters over sufficiently
large number fields from the use of bounded obstruction classes to build the
noncommutative lifts. The finite group argument combining them is below. -/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H1_R1
open NumberField IntermediateField InverseGalois

/- The first assertion supplies a totally complex base above each prescribed
finite quotient. For fixed central extensions and ramification cutoff there
are finitely many scalar factor sets modulo locally constant coboundaries.
Here v is a residue map on the absolute integers, σ a Frobenius lift and I
the corresponding inertia condition. The two local alternatives allow
unramified or cyclic decomposition images. -/
def H1 : Prop :=
  ∀ (H : Type) [Group H] [Finite H], InverseGalois.IsRealizable ℚ H →
  ∀ (p m : ℕ) [Fact p.Prime] [NeZero m],
  ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K),
  letI : Algebra ℚ K := K.algebra'
  ∃ (_ : IsGalois ℚ K) (_ : IsTotallyComplex K) (_ : HasEnoughRootsOfUnity K p)
    (_ : HasEnoughRootsOfUnity K m) (ρ : Gal(K/ℚ) →* H), Function.Surjective ρ ∧
  (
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
        ∀ x y, z (f x * f y * (f (x*y))⁻¹) - c (x,y) = b x + b y - b (x*y))

/- The second assertion uses that finiteness property over a given field
to realize the semidirect products of its Galois group by p-groups. -/
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
  letI : Algebra ℚ K := K.algebra'
  ∀ [IsGalois ℚ K] [IsTotallyComplex K] (p m : ℕ) [Fact p.Prime] [NeZero m]
    [HasEnoughRootsOfUnity K p] [HasEnoughRootsOfUnity K m],
  (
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
        ∀ x y, z (f x * f y * (f (x*y))⁻¹) - c (x,y) = b x + b y - b (x*y)) →
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → (∀ x : P, x^m = 1) →
  ∀ A : Gal(K/ℚ) →* MulAut P, InverseGalois.IsRealizable ℚ (SemidirectProduct P Gal(K/ℚ) A)

section
open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem normal_prime_in (R : Subgroup G) [R.Normal] [Group.IsSolvable R] (hn : R ≠ ⊥) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A : Subgroup G), A.Normal ∧ A ≠ ⊥ ∧
      IsPGroup p A ∧ A ≤ R := by
  let : Nontrivial R := R.nontrivial_iff_ne_bot.mpr hn
  have h : ∃ n, derivedSeries R n ≠ ⊥ ∧ derivedSeries R (n+1) = ⊥ := by
    by_contra! hc
    obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := R)
    suffices ∀ k, derivedSeries R k ≠ ⊥ from this n hn
    intro k
    induction k with
    | zero => rw [derivedSeries_zero]; exact top_ne_bot
    | succ k ih => exact hc k ih
  obtain ⟨n,h1,h2⟩ := h
  let D := (derivedSeries R n).map R.subtype
  let : D.Normal := by unfold D; infer_instance
  have hD : D ≠ ⊥ := fun h => h1 (Subgroup.map_subtype_inj.mp (h.trans (Subgroup.map_bot _).symm))
  let : Nontrivial D := D.nontrivial_iff_ne_bot.mpr hD
  have hcomm : IsMulCommutative D := by
    apply commutator_self_eq_bot_iff.mp
    unfold D
    rw [← map_commutator,← derivedSeries_succ,h2,Subgroup.map_bot]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card_iff_nontrivial.mpr
    (inferInstance : Nontrivial D)).ne'
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p D := default
  have hP : P.Normal := ⟨fun a ha b => by
    rw [isMulCommutative_iff.mp hcomm b a,mul_inv_cancel_right]; exact ha⟩
  let : P.Characteristic := P.characteristic_of_normal hP
  refine ⟨p,inferInstance,P.map D.subtype,inferInstance,?_,P.isPGroup'.map _,
    (map_subtype_le _).trans (map_subtype_le _)⟩
  intro he
  exact P.ne_bot_of_dvd_card hd (map_subtype_inj.mp (he.trans (Subgroup.map_bot _).symm))

variable {p : ℕ} [Fact p.Prime]

theorem sylow_image_top {A : Type*} [Group A] (hA : IsPGroup p A) {u : G →* A}
    (hu : Function.Surjective u) (P : Sylow p G) : P.map u = ⊤ :=
  ((P.mapSurjective hu).is_maximal' (hA.to_subgroup ⊤) le_top).symm

theorem lift_frattini (A : Subgroup (G ⧸ frattini G)) [A.Normal]
    (ha : A ≠ ⊥) (hA : IsPGroup p A) :
    ∃ P : Subgroup G, P.Normal ∧ IsPGroup p P ∧ ¬ P ≤ frattini G := by
  let π := QuotientGroup.mk' (frattini G)
  let N := A.comap π
  let u : N →* A := (π.comp N.subtype).codRestrict A (fun a => a.property)
  have hu : Function.Surjective u := by
    rintro ⟨a,ha⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) a
    exact ⟨⟨g,ha⟩,rfl⟩
  let S : Sylow p N := default
  let P := S.map N.subtype
  have h : Function.Surjective (u.comp S.toSubgroup.subtype) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp,range_subtype,sylow_image_top hA hu]
  have hN : N ≤ P ⊔ frattini G := by
    intro g hg
    obtain ⟨b,hb⟩ := h (u ⟨g,hg⟩)
    have he : b.val.val⁻¹ * g ∈ frattini G :=
      QuotientGroup.eq.mp (show π b.val.val = π g from congrArg Subtype.val hb)
    exact mem_sup_of_normal_right.mpr ⟨_,⟨b.val,b.property,rfl⟩,_,he,mul_inv_cancel_left _ _⟩
  have hp : P.Normal := by
    apply normalizer_eq_top_iff.mp
    apply frattini_nongenerating
    apply top_unique
    rw [← S.normalizer_sup_eq_top]
    exact sup_le le_sup_left (hN.trans (sup_le_sup le_normalizer le_rfl))
  refine ⟨P,hp,S.isPGroup'.map _,fun he => ha (bot_unique ?_)⟩
  intro x hx
  obtain ⟨b,hb⟩ := h ⟨x,hx⟩
  rw [Subgroup.mem_bot,← show π b.val.val = x from congrArg Subtype.val hb]
  exact (QuotientGroup.eq_one_iff _).mpr (he ⟨b.val,b.property,rfl⟩)

end

section
variable {G : Type} [Group G] [Finite G]

set_option maxHeartbeats 1000000 in
theorem prime_supplement (h1 : H1) (h2 : H2) (P H : Subgroup G) [P.Normal]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (h : P ⊔ H = ⊤)
    (hH : IsRealizable ℚ H) : IsRealizable ℚ G := by
  let : NeZero (Nat.card P) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨K,hK,hg,ht,hp,hn,ρ,hρ,hc⟩ := h1 H hH p (Nat.card P)
  let : Algebra ℚ K := K.algebra'
  let f := H.subtype.comp ρ
  let A : Gal(K/ℚ) →* MulAut P := MulAut.conjNormal.comp f
  let φ : SemidirectProduct P Gal(K/ℚ) A →* G :=
    SemidirectProduct.lift P.subtype f (fun _ => MonoidHom.ext fun _ => rfl)
  let : Finite (SemidirectProduct P Gal(K/ℚ) A) :=
    Finite.of_equiv (P × Gal(K/ℚ)) SemidirectProduct.equivProd.symm
  have hφ : Function.Surjective φ := by
    intro g
    have hg : g ∈ P ⊔ H := h.symm ▸ Subgroup.mem_top _
    obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    obtain ⟨c,hc⟩ := hρ ⟨b,hb⟩
    exact ⟨⟨⟨a,ha⟩,c⟩,congrArg (fun x : H => a*x.val) hc⟩
  exact OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2.realizable_of_quotient
    (h2 K p (Nat.card P) hc P hP (fun a => pow_card_eq_one') A) φ hφ

end

set_option maxHeartbeats 1000000 in
theorem realize_solvable (h1 : H1) (h2 : H2) (G : Type) [Group G] [Finite G]
    [Group.IsSolvable G] : IsRealizable ℚ G := by
  cases subsingleton_or_nontrivial G with
  | inl h => exact OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2.realizable_of_comm G (fun _ _ => Subsingleton.elim _ _)
  | inr h =>
    have ht : (⊤ : Subgroup (G ⧸ frattini G)) ≠ ⊥ := by
      intro he
      have hs : frattini G = ⊤ := by
        apply top_unique
        intro x _
        exact (QuotientGroup.eq_one_iff x).mp
          (Subgroup.mem_bot.mp (he ▸ Subgroup.mem_top (x : G ⧸ frattini G)))
      exact bot_ne_top (frattini_nongenerating (K := (⊥ : Subgroup G)) (by simp [hs]))
    obtain ⟨p,hp,A,hA,ha,hpa,_⟩ := normal_prime_in ⊤ ht
    obtain ⟨P,hP,hp',he⟩ := lift_frattini A ha hpa
    have hex : ∃ H : Subgroup G, IsCoatom H ∧ ¬ P ≤ H := by
      by_contra! h
      apply he
      unfold frattini Order.radical
      exact le_iInf fun H => le_iInf fun hH => h H hH
    obtain ⟨H,hm,hn⟩ := hex
    have hlt : H < P ⊔ H := lt_of_le_of_ne le_sup_right fun eq => hn (le_sup_left.trans eq.ge)
    have hcard : Nat.card H < Nat.card G :=
      lt_of_le_of_ne (Nat.card_le_card_of_injective H.subtype H.subtype_injective)
        (fun h => hm.ne_top (H.eq_top_of_card_eq h))
    exact prime_supplement h1 h2 P H hp' (hm.2 _ hlt) (realize_solvable h1 h2 H)
termination_by Nat.card G
decreasing_by exact hcard

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 G g f hs _
  exact ⟨G,g,f,realize_solvable h1 h2 G,MonoidHom.id G,Function.surjective_id⟩

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H1_R1
