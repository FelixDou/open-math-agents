import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R3
import Mathlib

/-!
# Local compactness and the metric ANR formulation in finite dimension

The all-dimensional argument is in BBPaths. A compact carrier argument
passes from a target to every fixed-endpoint path space over it. Iterating
this on a sphere would contract the identity in the absence of a compact
neighborhood. BBScope.normal_of_metric proves the converse by extending a
locally closed embedding coordinatewise from any closed copy in a normal space.

Parts of the preliminaries, carrier argument and the Brouwer theorem use
previously merged Left to Solve proofs. Their sources are credited inline.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/reductions/BingBorsuk.bing_borsuk_conjecture.R1.lean#L36-L127 (via LTS Wiki)
namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1

open Set Filter Topology TopologicalSpace
open scoped ENNReal Manifold

theorem exists_closedEmbedding_convex_lp {X : Type*} [MetricSpace X] (x₀ : X) :
    ∃ (C : Set (lp (fun _ : X => ℝ) ∞)), Convex ℝ C ∧
      ∃ e : X → C, Topology.IsClosedEmbedding e := by
  let k_emb : X → lp (fun _ : X => ℝ) ∞ := fun a =>
    ⟨fun y => dist a y - dist x₀ y, by
      apply memℓp_infty
      exact ⟨dist a x₀, by rintro _ ⟨y, rfl⟩; exact abs_dist_sub_le a x₀ y⟩⟩
  have hk_coe : ∀ a y : X, (k_emb a : X → ℝ) y = dist a y - dist x₀ y := fun _ _ => rfl
  have hk_isom : Isometry k_emb := by
    refine Isometry.of_dist_eq fun a b => le_antisymm ?_ ?_
    · rw [dist_eq_norm]
      refine lp.norm_le_of_forall_le dist_nonneg fun y => ?_
      simp only [lp.coeFn_sub, Pi.sub_apply, hk_coe, Real.norm_eq_abs]
      convert abs_dist_sub_le a b y using 2
      ring
    · rw [dist_eq_norm]
      have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (k_emb a - k_emb b) b
      simp only [lp.coeFn_sub, Pi.sub_apply, hk_coe, dist_self, zero_sub, sub_neg_eq_add,
        sub_add_cancel, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h1
      exact h1
  let C : Set (lp (fun _ : X => ℝ) ∞) := convexHull ℝ (Set.range k_emb)
  have hC_conv : Convex ℝ C := convex_convexHull ℝ (Set.range k_emb)
  let e : X → C := fun a => ⟨k_emb a, subset_convexHull ℝ (Set.range k_emb) ⟨a, rfl⟩⟩
  have he_isom : Isometry e := Isometry.of_dist_eq fun a b => hk_isom.dist_eq a b
  have he_closed : IsClosed (Set.range e) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    rw [Metric.mem_closure_iff] at hz
    obtain ⟨ι, hfin, w, a_pt, hw0, hw1, ha_mem, hz_eq⟩ :=
      mem_convexHull_iff_exists_fintype.mp z.2
    let _ : Fintype ι := hfin
    choose p hp using fun i : ι => ha_mem i
    have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ i : ι, w i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw0 i)
      linarith
    obtain ⟨i₀, hwi₀⟩ := hex_pos
    have hdist0 : dist z (e (p i₀)) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
      rw [zero_add]
      let δ := min (w i₀ * (ε / 2)) (ε / 2)
      have hδ : 0 < δ := lt_min (mul_pos hwi₀ (half_pos hε)) (half_pos hε)
      obtain ⟨_, ⟨q, rfl⟩, hzq⟩ := hz δ hδ
      have hnorm_lt : ‖z.1 - k_emb q‖ < δ := by
        rw [← dist_eq_norm]
        exact hzq
      have heval_le : |(z.1 - k_emb q : X → ℝ) q| ≤ ‖z.1 - k_emb q‖ := by
        simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (z.1 - k_emb q) q
      have hz_eval : (z.1 - k_emb q : X → ℝ) q = ∑ i : ι, w i * dist (p i) q := by
        have hcoe_sum : (z.1 : X → ℝ) q = ∑ i : ι, w i * (k_emb (p i) : X → ℝ) q := by
          classical
          rw [← hz_eq]
          simp_rw [← hp]
          have hval : ∀ s : Finset ι,
              ((∑ i ∈ s, w i • k_emb (p i) : lp (fun _ : X => ℝ) ∞) : X → ℝ) q =
                ∑ i ∈ s, w i * (k_emb (p i) : X → ℝ) q := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ih =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj, lp.coeFn_add, Pi.add_apply,
                lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
          exact hval Finset.univ
        simp only [Pi.sub_apply, hcoe_sum, hk_coe, dist_self, zero_sub,
          sub_neg_eq_add]
        have hsplit : ∑ i : ι, w i * (dist (p i) q - dist x₀ q) =
            (∑ i : ι, w i * dist (p i) q) - (∑ i : ι, w i) * dist x₀ q := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hsplit, hw1, one_mul, sub_add_cancel]
      have hterm_le : w i₀ * dist (p i₀) q ≤ ∑ i : ι, w i * dist (p i) q :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hw0 i) dist_nonneg) (Finset.mem_univ i₀)
      have hprod_lt : w i₀ * dist (p i₀) q < w i₀ * (ε / 2) := by
        have h1 : ∑ i : ι, w i * dist (p i) q ≤ |(z.1 - k_emb q : X → ℝ) q| := by
          rw [← hz_eval]; exact le_abs_self _
        exact lt_of_le_of_lt (hterm_le.trans (h1.trans heval_le))
          (lt_of_lt_of_le hnorm_lt (min_le_left _ _))
      have hpq_lt : dist (p i₀) q < ε / 2 := lt_of_mul_lt_mul_left hprod_lt hwi₀.le
      have he_pq : dist (e q) (e (p i₀)) < ε / 2 := by
        rw [he_isom.dist_eq, dist_comm]; exact hpq_lt
      have hzq_half : dist z (e q) < ε / 2 := lt_of_lt_of_le hzq (min_le_right _ _)
      linarith [dist_triangle z (e q) (e (p i₀))]
    have hzeq : z = e (p i₀) := dist_eq_zero.mp hdist0
    exact ⟨p i₀, hzeq.symm⟩
  exact ⟨C, hC_conv, e, ⟨he_isom.isEmbedding, he_closed⟩⟩


end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1
namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1

open Set Filter Topology TopologicalSpace
open scoped ENNReal
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/reductions/BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.lean#L41-L96 (via LTS Wiki)
theorem locallyCompact_of_one_compact_neighborhood {Y : Type*}
    [TopologicalSpace Y] [RegularSpace Y] [HomogeneousSpace Y]
    {K : Set Y} (hK : IsCompact K) (hne : (interior K).Nonempty) :
    LocallyCompactSpace Y := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨fun y V hV => ?_⟩
  obtain ⟨f, hf⟩ := HomogeneousSpace.is_transitive x y
  have hc := hK.image f.continuous
  have hmem : f '' K ∈ 𝓝 y := by
    rw [← hf, ← f.map_nhds_eq]
    exact Filter.image_mem_map (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨C, hC, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset (Filter.inter_mem hV hmem)
  exact ⟨C, hC, hsub.trans inter_subset_left,
    hc.of_isClosed_subset hclosed (hsub.trans inter_subset_right)⟩

/-- A normal-space ANR has nullhomotopic inclusions of sufficiently small
neighborhoods into any prescribed neighborhood. -/
theorem locallyContractible_of_metrizable_anr (X : Type)
    [TopologicalSpace X] [MetrizableSpace X] [IsAbsoluteNeighborhoodRetract X] :
    LocallyContractibleSpace X := by
  intro x W hW
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨C, hC, e, he⟩ :=
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.exists_closedEmbedding_convex_lp x
  obtain ⟨U, r, hU, hrange, hcont, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract C e he
  have hex : e x ∈ U := hrange ⟨x, rfl⟩
  have hW' : W ∈ 𝓝 (r (e x)) := by rwa [hret]
  have hu : U ∩ r ⁻¹' W ∈ 𝓝 (e x) :=
    Filter.inter_mem (hU.mem_nhds hex) ((hcont.continuousAt (hU.mem_nhds hex)).preimage_mem_nhds hW')
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu
  let B : Set C := Metric.ball (e x) δ
  let S : Set (lp (fun _ : X => ℝ) ∞) := C ∩ Metric.ball (e x).1 δ
  let inc : S → C := fun y => ⟨y.1, y.2.1⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hincB (z : S) : inc z ∈ B := z.2.2
  let V : Set X := e ⁻¹' B
  have hV : V ∈ 𝓝 x := he.continuous.continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hVW : V ⊆ W := fun y hy => hret y ▸ (hball hy).2
  refine ⟨V, hVW, hV, ?_⟩
  have hconv : Convex ℝ S := hC.inter (convex_ball _ _)
  let : ContractibleSpace S := hconv.contractibleSpace
    ⟨(e x).1, (e x).2, Metric.mem_ball_self hδ⟩
  let v : C(V, S) :=
    ⟨fun y => ⟨(e y.1).1, (e y.1).2, y.2⟩,
      (continuous_subtype_val.comp (he.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hgc : Continuous (r ∘ inc) := continuousOn_univ.mp
    (hcont.comp hinc.continuousOn fun z _ => (hball (hincB z)).1)
  let g : C(S, W) :=
    ⟨fun z => ⟨r (inc z), (hball (hincB z)).2⟩, hgc.subtype_mk _⟩
  have hnull := ((id_nullhomotopic S).comp_right g).comp_left v
  have heq : (g.comp (ContinuousMap.id S)).comp v = ContinuousMap.inclusion hVW := by
    ext y
    exact hret y.1
  exact heq ▸ hnull


end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/proofs/BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H1.lean#L399-L752 (via LTS Wiki)
section

open Set Topology

namespace BingBorsukCompactOrbit

variable {X : Type*} [TopologicalSpace X]

/-- The restriction of an ambient homeomorphism to a fixed compact set. -/
def restrictHomeomorph (D : Set X) (h : X ≃ₜ X) : C(D, X) :=
  ⟨fun x => h x.1, h.continuous.comp continuous_subtype_val⟩

/-- An orbitwise small-motion condition on a compact set makes it a compact neighborhood
somewhere. The topology on restrictions alone supplies the countable covering. -/
theorem interior_nonempty_of_orbit_locally_stable
    [T2Space X] [SecondCountableTopology X] [BaireSpace X]
    {D : Set X} (hD : IsCompact D) {p : X}
    (htrans : ∀ x : X, ∃ h : X ≃ₜ X, h p = x)
    (U : Set C(D, X)) (hU : IsOpen U)
    (hid : restrictHomeomorph D (Homeomorph.refl X) ∈ U)
    (hs : ∀ g : X ≃ₜ X, restrictHomeomorph D g ∈ U → g p ∈ D) :
    (interior D).Nonempty := by
  let : Nonempty X := ⟨p⟩
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let post (q : X ≃ₜ X) : C(X, X) := ⟨q.symm, q.symm.continuous⟩
  let V (q : X ≃ₜ X) : Set C(D, X) :=
    (post q).comp ⁻¹' U
  have hV (q : X ≃ₜ X) : IsOpen (V q) :=
    hU.preimage (post q).continuous_postcomp
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  let : Countable T := hT.to_subtype
  have hcoverX : (⋃ q : T, (q.1 : X → X) '' D) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨h, hh⟩ := htrans x
    have hself : restrictHomeomorph D h ∈ V h := by
      change (post h).comp (restrictHomeomorph D h) ∈ U
      have heq : (post h).comp (restrictHomeomorph D h) =
          restrictHomeomorph D (Homeomorph.refl X) := by
        ext y
        exact h.symm_apply_apply y.1
      rwa [heq]
    have hhV : restrictHomeomorph D h ∈ ⋃ q ∈ T, V q := by
      rw [hcover]
      exact mem_iUnion.mpr ⟨h, hself⟩
    obtain ⟨q, hq, hhq⟩ := mem_iUnion₂.mp hhV
    have hgp : q.symm (h p) ∈ D := hs (h.trans q.symm) hhq
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, q.symm (h p), hgp, ?_⟩
    change q (q.symm (h p)) = x
    rw [q.apply_symm_apply, hh]
  obtain ⟨q, hq⟩ := nonempty_interior_of_iUnion_of_closed
    (fun q : T => (hD.image q.1.continuous).isClosed) hcoverX
  rw [← q.1.image_interior] at hq
  exact hq.of_image


end BingBorsukCompactOrbit

end

section

open Set Topology Metric

namespace BingBorsukControlledHomotopy

/-- Near the inclusion of a compact subset, every map can be joined to the
inclusion by a homotopy with compact trace inside a prescribed open set.
The hypothesis is the convex neighborhood retraction available for a metric ANR. -/
theorem exists_controlled_trace {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) (e : C(X, C)) (r : C → X)
    {U : Set C} (hU : IsOpen U) (hr : ContinuousOn r U)
    (heU : ∀ x, e x ∈ U) (hret : ∀ x, r (e x) = x)
    {A O : Set X} (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ V : Set C(A, X), IsOpen V ∧ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ∈ V ∧
      ∀ f ∈ V, ∃ H : C(unitInterval × A, X),
        (∀ a, H (0, a) = a.val) ∧ (∀ a, H (1, a) = f a) ∧ range H ⊆ O := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let idA : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let W : Set C := U ∩ r ⁻¹' O
  have hW : IsOpen W := hr.isOpen_inter_preimage hU hO
  have hKW : range (e.comp idA) ⊆ W := by
    rintro _ ⟨a, rfl⟩
    change e a.val ∈ U ∧ r (e a.val) ∈ O
    refine ⟨heU a, ?_⟩
    rw [hret]
    exact hAO a.property
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_range (e.comp idA).continuous).exists_thickening_subset_open
    hW hKW
  let V : Set C(A, X) := e.comp ⁻¹' ball (e.comp idA) δ
  refine ⟨V, isOpen_ball.preimage e.continuous_postcomp, mem_ball_self hδ, ?_⟩
  intro f hf
  have hclose (a : A) : dist (e (f a)) (e a) < δ :=
    (ContinuousMap.dist_lt_iff hδ).mp hf a
  let seg (ta : unitInterval × A) : C :=
    ⟨AffineMap.lineMap (e ta.2).val (e (f ta.2)).val (ta.1 : ℝ),
      hC.lineMap_mem (e ta.2).property (e (f ta.2)).property ta.1.property⟩
  have hseg (ta : unitInterval × A) : seg ta ∈ W := by
    apply hthick
    apply mem_thickening_iff.mpr
    refine ⟨e ta.2, ⟨ta.2, rfl⟩, ?_⟩
    change dist (AffineMap.lineMap (e ta.2).val (e (f ta.2)).val (ta.1 : ℝ)) (e ta.2).val < δ
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ta.1.property.1, ← dist_eq_norm]
    have hle : (ta.1 : ℝ) * dist (e (f ta.2)).val (e ta.2).val ≤
        dist (e (f ta.2)).val (e ta.2).val := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ta.1.property.2
        (show 0 ≤ dist (e (f ta.2)).val (e ta.2).val from dist_nonneg)
    exact hle.trans_lt (hclose ta.2)
  have hcont : Continuous seg := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  let H : C(unitInterval × A, X) :=
    ⟨r ∘ seg, continuousOn_univ.mp (hr.comp hcont.continuousOn (fun ta _ => (hseg ta).1))⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro a
    change r (seg (0, a)) = a.val
    rw [show seg (0, a) = e a from Subtype.ext (AffineMap.lineMap_apply_zero _ _), hret]
  · intro a
    change r (seg (1, a)) = f a
    rw [show seg (1, a) = e (f a) from Subtype.ext (AffineMap.lineMap_apply_one _ _), hret]
  · rintro _ ⟨ta, rfl⟩
    exact (hseg ta).2

end BingBorsukControlledHomotopy

end

section

open Set Metric Topology
open scoped BigOperators

namespace BingBorsukCoverDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem dense_compl_of_direction_ne_top (S : AffineSubspace ℝ E)
    (hS : (S : Set E).Nonempty) (hproper : S.direction ≠ ⊤) : Dense (S : Set E)ᶜ := by
  obtain ⟨q, hq⟩ := hS
  have hd : Dense (S.direction : Set E)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
    exact fun h => hproper (S.direction.eq_top_of_nonempty_interior' h)
  let e : E ≃ₜ E := Homeomorph.addRight (-q)
  have he := e.isOpenQuotientMap.dense_preimage_iff.mpr hd
  convert he using 1
  ext x
  change (x ∉ (S : Set E)) ↔ x + -q ∉ (S.direction : Set E)
  rw [← sub_eq_add_neg]
  apply not_congr
  change x ∈ S ↔ x - q ∈ S.direction
  have hback : (x - q) +ᵥ q = x := by simp [vadd_eq_add]
  rw [← S.vadd_mem_iff_mem_direction (x - q) hq, hback]

/-- A single sufficiently small translation avoids all affine combinations
supported on at most the dimension of the ambient vector space. -/
private theorem exists_small_avoiding {ι : Type*} [Fintype ι] (v : ι → E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E, ‖a‖ < ε ∧ ∀ (t : Finset ι), t.Nonempty →
      t.card ≤ Module.finrank ℝ E → a ∉ affineSpan ℝ (v '' (t : Set ι)) := by
  classical
  let J := {t : Finset ι // t.Nonempty ∧ t.card ≤ Module.finrank ℝ E}
  let S (t : J) : AffineSubspace ℝ E := affineSpan ℝ (v '' (t.1 : Set ι))
  have hS (t : J) : (S t : Set E).Nonempty :=
    ((show (t.1 : Set ι).Nonempty from t.2.1).image v).mono (subset_affineSpan ℝ _)
  have hdirection (t : J) : (S t).direction ≠ ⊤ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero t.2.1.card_ne_zero
    have hle : Module.finrank ℝ (S t).direction ≤ k := by
      change Module.finrank ℝ (affineSpan ℝ (v '' (t.1 : Set ι))).direction ≤ k
      rw [direction_affineSpan, ← Finset.coe_image]
      exact finrank_vectorSpan_image_finset_le ℝ v t.1 hk
    intro htop
    rw [htop, finrank_top] at hle
    have hcard := t.2.2
    omega
  have hopen (t : J) : IsOpen (S t : Set E)ᶜ := (S t).closed_of_finiteDimensional.isOpen_compl
  have hdense (t : J) : Dense (S t : Set E)ᶜ :=
    dense_compl_of_direction_ne_top (S t) (hS t) (hdirection t)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨a, hball, ha⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty
    (ball 0 ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  refine ⟨a, by simpa [dist_zero_right] using hball, fun t ht hcard => ?_⟩
  exact mem_iInter.mp ha (⟨t, ht, hcard⟩ : J)

omit [FiniteDimensional ℝ E] in
private theorem sum_mem_affineSpan {ι : Type*} [Fintype ι] (v : ι → E)
    (b : ι → ℝ) (hb : ∑ i, b i = 1) (t : Finset ι) (ht : ∀ i ∉ t, b i = 0) :
    (∑ i, b i • v i) ∈ affineSpan ℝ (v '' (t : Set ι)) := by
  have h := affineCombination_mem_affineSpan_image (s := Finset.univ) (s' := (t : Set ι))
    hb (fun i _ hi => ht i hi) v
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hb (0 : E),
    Finset.weightedVSubOfPoint_apply] at h
  simpa only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] using h

/-- A continuous map from a compact subset can be uniformly approximated by a
nowhere-zero map defined on the whole space, when the target vector space has
dimension strictly greater than the finite-cover dimension of the source. -/
theorem exists_nonzero_approximation {X : Type*} [MetricSpace X] {n : ℕ}
    (hdim : HasLebesgueCoveringDimensionLE X n) (hrank : n + 1 ≤ Module.finrank ℝ E)
    {K : Set X} (hK : IsCompact K) (f : C(K, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, E), (∀ x, g x ≠ 0) ∧ ∀ x : K, ‖g x - f x‖ < ε := by
  classical
  have hhalf : 0 < ε / 2 := half_pos hε
  have hrelative (p : K) : IsOpen (f ⁻¹' ball (f p) (ε / 2)) :=
    isOpen_ball.preimage f.continuous
  choose U hUo hUeq using fun p => isOpen_induced_iff.mp (hrelative p)
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro x hx
    let p : K := ⟨x, hx⟩
    apply mem_iUnion.mpr
    refine ⟨p, ?_⟩
    change p ∈ Subtype.val ⁻¹' U p
    rw [hUeq p]
    exact mem_ball_self hhalf
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUo hcover
  let C : Set (Set X) := insert Kᶜ (U '' (s : Set K))
  have hCf : C.Finite := ((s.finite_toSet).image U).insert _
  have hCo : ∀ A ∈ C, IsOpen A := by
    intro A hA
    rcases hA with rfl | ⟨p, _, rfl⟩
    · exact hK.isClosed.isOpen_compl
    · exact hUo p
  have hCu : ⋃₀ C = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨p, hp⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨hps, hpx⟩ := mem_iUnion.mp hp
      exact mem_sUnion.mpr ⟨U p, Or.inr ⟨p, hps, rfl⟩, hpx⟩
    · exact mem_sUnion.mpr ⟨Kᶜ, Or.inl rfl, hx⟩
  obtain ⟨V, hVf, hVo, hVu, href, hmult⟩ := hdim C hCf hCo hCu
  have hchoice (i : V) : ∃ a : E, ∀ x : K, x.val ∈ i.val → ‖a - f x‖ ≤ ε / 2 := by
    obtain ⟨A, hA, hi⟩ := href i i.property
    rcases hA with rfl | ⟨p, _, rfl⟩
    · exact ⟨0, fun x hx => (hi hx x.property).elim⟩
    · refine ⟨f p, fun x hx => ?_⟩
      have hm : x ∈ Subtype.val ⁻¹' U p := hi hx
      rw [hUeq p] at hm
      simpa [← dist_eq_norm, dist_comm (f p)] using (mem_ball.mp hm).le
  choose v hv using hchoice
  let : Fintype V := hVf.fintype
  have hVic : (univ : Set X) ⊆ ⋃ i : V, (i : Set X) := by
    rw [← hVu]
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨A, hA⟩, hxA⟩
  obtain ⟨b, hb⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : V => (i : Set X)) (fun i => hVo i i.property) hVic
  have hsum (x : X) : ∑ i : V, b i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using b.sum_eq_one (mem_univ x)
  have hsupp (x : X) (i : V) (hi : b i x ≠ 0) : x ∈ (i : Set X) :=
    hb i (subset_tsupport _ hi)
  let F : C(X, E) := ⟨fun x => ∑ i : V, b i x • v i,
    continuous_finsetSum _ (fun i _ => (b i).continuous.smul continuous_const)⟩
  obtain ⟨a, ha, hav⟩ := exists_small_avoiding v hhalf
  refine ⟨F - ContinuousMap.const X a, ?_, ?_⟩
  · intro x hzero
    let t : Finset V := Finset.univ.filter (fun i => b i x ≠ 0)
    have ht : ∀ i ∉ t, b i x = 0 := by simp [t]
    have htne : t.Nonempty := by
      by_contra h
      have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hz (i : V) : b i x = 0 := ht i (by simp [he])
      have hsumx := hsum x
      simp [hz] at hsumx
    have hcard : (t.card : ℕ∞) ≤ (n + 1 : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      refine (Set.encard_le_encard_of_injOn (f := Subtype.val) ?_
        Subtype.val_injective.injOn).trans (hmult x)
      intro i hi
      exact ⟨i.property, hsupp x i ((Finset.mem_filter.mp hi).2)⟩
    have hsmall : t.card ≤ Module.finrank ℝ E := (by exact_mod_cast hcard : t.card ≤ n + 1).trans hrank
    apply hav t htne hsmall
    have hFa : F x = a := sub_eq_zero.mp hzero
    rw [← hFa]
    exact sum_mem_affineSpan v (fun i => b i x) (hsum x) t ht
  · intro x
    have hclose : ‖F x - f x‖ ≤ ε / 2 := by
      have heq : F x - f x = ∑ i : V, b i x • (v i - f x) := by
        simp only [F, ContinuousMap.coe_mk, smul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_smul, hsum, one_smul]
      rw [heq]
      calc
        _ ≤ ∑ i : V, ‖b i x • (v i - f x)‖ := norm_sum_le _ _
        _ ≤ ∑ i : V, b i x * (ε / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : b i x = 0
          · simp [hi]
          · rw [norm_smul, Real.norm_of_nonneg (b.nonneg i x)]
            exact mul_le_mul_of_nonneg_left (hv i x (hsupp x i hi)) (b.nonneg i x)
        _ = ε / 2 := by rw [← Finset.sum_mul, hsum, one_mul]
    change ‖F x - a - f x‖ < ε
    rw [sub_right_comm]
    have hb := norm_sub_le (F x - f x) a
    linarith

/-- If a target retracts from a punctured normed space of the indicated
dimension, every map on a nonempty compact subset is homotopic to the
restriction of some map defined on the whole source. -/
theorem homotopic_to_restriction {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {n : ℕ} (hdim : HasLebesgueCoveringDimensionLE X n)
    (hrank : n + 1 ≤ Module.finrank ℝ E)
    (j : C(Y, E)) (hj : ∀ y, j y ≠ 0)
    (r : C({a : E // a ≠ 0}, Y)) (hret : ∀ y, r ⟨j y, hj y⟩ = y)
    {K : Set X} (hK : IsCompact K) (hnK : K.Nonempty) (f : C(K, Y)) :
    ∃ G : C(X, Y), f.Homotopic
      (G.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  let h : C(K, E) := j.comp f
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set K).Nonempty from ⟨⟨hnK.choose, hnK.choose_spec⟩, mem_univ _⟩)
    h.continuous.norm.continuousOn
  obtain ⟨g, hg, hnear⟩ := exists_nonzero_approximation hdim hrank hK h
    (norm_pos_iff.mpr (hj (f p)))
  let G : C(X, Y) := r.comp ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩
  let segment (tx : unitInterval × K) : E :=
    h tx.2 + (tx.1 : ℝ) • (g tx.2 - h tx.2)
  have hseg (tx : unitInterval × K) : segment tx ≠ 0 := by
    intro hz
    have hadd : h tx.2 + (tx.1 : ℝ) • (g tx.2 - h tx.2) = 0 := hz
    have heq : (tx.1 : ℝ) • (g tx.2 - h tx.2) = -h tx.2 :=
      eq_neg_of_add_eq_zero_right hadd
    have hn : ‖h tx.2‖ ≤ ‖g tx.2 - h tx.2‖ := by
      calc
        _ = ‖(tx.1 : ℝ) • (g tx.2 - h tx.2)‖ := by rw [heq, norm_neg]
        _ = (tx.1 : ℝ) * ‖g tx.2 - h tx.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg tx.1.property.1]
        _ ≤ _ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right tx.1.property.2 (norm_nonneg _)
    exact (not_lt_of_ge ((hp (mem_univ tx.2)).trans hn)) (hnear tx.2)
  have hcont : Continuous segment :=
    (h.continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((g.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
          (h.continuous.comp continuous_snd)))
  refine ⟨G, ⟨{
    toFun := fun tx => r ⟨segment tx, hseg tx⟩
    continuous_toFun := r.continuous.comp (hcont.subtype_mk _)
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩⟩
  · have heq : segment (0, x) = j (f x) := by simp [segment, h]
    exact (congrArg r (Subtype.ext heq)).trans (hret (f x))
  · apply congrArg r
    apply Subtype.ext
    change segment (1, x) = g x
    simp [segment, add_sub_cancel]

end BingBorsukCoverDimension

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/proofs/BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H1.lean#L1484-L2206 (via LTS Wiki)
section

open Set Topology TopologicalSpace Metric

namespace BingBorsukCompleteANR

universe u

/-- The topology coincides with the old one along `A` and makes every other point isolated. -/
structure IsolateComplement {Y : Type*} (A : Set Y) where
  val : Y

namespace IsolateComplement

variable {Y : Type*} {A : Set Y}

instance [TopologicalSpace Y] : TopologicalSpace (IsolateComplement A) where
  IsOpen U := ((IsolateComplement.mk ⁻¹' U) ∩ A) ⊆ interior (IsolateComplement.mk ⁻¹' U)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    rw [preimage_inter, interior_inter]
    rintro x ⟨⟨hxU, hxV⟩, hxA⟩
    exact ⟨hU ⟨hxU, hxA⟩, hV ⟨hxV, hxA⟩⟩
  isOpen_sUnion S hS := by
    rintro x ⟨hx, hxA⟩
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact interior_mono (preimage_mono (subset_sUnion_of_mem hU)) (hS U hU ⟨hxU, hxA⟩)

theorem isOpen_iff [TopologicalSpace Y] (U : Set (IsolateComplement A)) :
    IsOpen U ↔ ((IsolateComplement.mk ⁻¹' U) ∩ A) ⊆ interior (IsolateComplement.mk ⁻¹' U) :=
  Iff.rfl

theorem continuous_val [TopologicalSpace Y] : Continuous (val : IsolateComplement A → Y) := by
  rw [continuous_def]
  intro U hU
  apply (isOpen_iff _).mpr
  change U ∩ A ⊆ interior U
  rw [hU.interior_eq]
  exact inter_subset_left

theorem open_union_isolated [TopologicalSpace Y] {U V : Set Y} (hU : IsOpen U)
    (hV : Disjoint V A) : IsOpen ((val : IsolateComplement A → Y) ⁻¹' (U ∪ V)) := by
  apply (isOpen_iff _).mpr
  rintro x ⟨hxU | hxV, hxA⟩
  · have hxU' : x ∈ interior U := by rwa [hU.interior_eq]
    exact interior_mono (subset_union_left (s := U) (t := V)) hxU'
  · exact (disjoint_left.mp hV hxV hxA).elim

private theorem notMem_closure_of_isClosed [TopologicalSpace Y] {G : Set (IsolateComplement A)}
    (hG : IsClosed G) {x : Y} (hxA : x ∈ A) (hxG : IsolateComplement.mk x ∉ G) :
    x ∉ closure (IsolateComplement.mk ⁻¹' G) := by
  have h := (isOpen_iff _).mp hG.isOpen_compl ⟨hxG, hxA⟩
  rwa [preimage_compl, interior_compl] at h

instance [MetricSpace Y] : NormalSpace (IsolateComplement A) where
  normal F G hF hG hFG := by
    rcases F.eq_empty_or_nonempty with rfl | hFn
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, by simp⟩
    rcases G.eq_empty_or_nonempty with rfl | hGn
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, by simp⟩
    let f : Set Y := IsolateComplement.mk ⁻¹' F
    let g : Set Y := IsolateComplement.mk ⁻¹' G
    have hfn : f.Nonempty := by obtain ⟨⟨x⟩, hx⟩ := hFn; exact ⟨x, hx⟩
    have hgn : g.Nonempty := by obtain ⟨⟨x⟩, hx⟩ := hGn; exact ⟨x, hx⟩
    have hfg : Disjoint f g := hFG.preimage IsolateComplement.mk
    let V (a b : Set Y) : Set Y := {y | infDist y a < infDist y b}
    have hV (a b : Set Y) : IsOpen (V a b) :=
      isOpen_lt (continuous_infDist_pt a) (continuous_infDist_pt b)
    let W (a b : Set Y) : Set Y := V a b ∪ (a \ A)
    have hW (a b : Set Y) : IsOpen ((val : IsolateComplement A → Y) ⁻¹' W a b) :=
      open_union_isolated (hV a b) disjoint_sdiff_left
    have hsub (B C : Set (IsolateComplement A)) (hC : IsClosed C) (hBC : Disjoint B C)
        (hCn : (IsolateComplement.mk ⁻¹' C : Set Y).Nonempty) :
        B ⊆ val ⁻¹' W (IsolateComplement.mk ⁻¹' B) (IsolateComplement.mk ⁻¹' C) := by
      rintro ⟨x⟩ hx
      by_cases hxA : x ∈ A
      · left
        change infDist x (IsolateComplement.mk ⁻¹' B) < infDist x (IsolateComplement.mk ⁻¹' C)
        rw [infDist_zero_of_mem (show x ∈ IsolateComplement.mk ⁻¹' B from hx)]
        exact (infDist_pos_iff_notMem_closure hCn).mp
          (notMem_closure_of_isClosed hC hxA (disjoint_left.mp hBC hx))
      · exact Or.inr ⟨hx, hxA⟩
    refine ⟨val ⁻¹' W f g, val ⁻¹' W g f, hW f g, hW g f,
      hsub F G hG hFG hgn, hsub G F hF hFG.symm hfn, ?_⟩
    apply Disjoint.preimage
    apply disjoint_left.mpr
    rintro x (h₁ | ⟨h₁, -⟩) (h₂ | ⟨h₂, -⟩)
    · exact (lt_asymm (show infDist x f < infDist x g from h₁)) h₂
    · change infDist x f < infDist x g at h₁
      rw [infDist_zero_of_mem h₂] at h₁
      exact (not_lt_of_ge infDist_nonneg) h₁
    · change infDist x g < infDist x f at h₂
      rw [infDist_zero_of_mem h₁] at h₂
      exact (not_lt_of_ge infDist_nonneg) h₂
    · exact disjoint_left.mp hfg h₁ h₂

theorem closedEmbedding_into_modified {X : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : IsEmbedding e) :
    IsClosedEmbedding (fun x => (⟨e x⟩ : IsolateComplement (range e))) := by
  let j : X → IsolateComplement (range e) := fun x => ⟨e x⟩
  have hj : Continuous j := by
    rw [continuous_def]
    intro U hU
    have hpre : j ⁻¹' U = e ⁻¹' interior (IsolateComplement.mk ⁻¹' U) := by
      ext x
      exact ⟨fun hx => (isOpen_iff _).mp hU ⟨hx, mem_range_self x⟩,
        fun hx => interior_subset (s := IsolateComplement.mk ⁻¹' U) hx⟩
    rw [hpre]
    exact isOpen_interior.preimage he.continuous
  refine ⟨⟨IsInducing.of_comp hj continuous_val he.isInducing,
      fun x y h => he.injective (congrArg val h)⟩, ?_⟩
  refine ⟨?_⟩
  change IsOpen (range j)ᶜ
  apply (isOpen_iff _).mpr
  rintro x ⟨hx, ⟨a, rfl⟩⟩
  exact (hx (mem_range_self a)).elim

/-- Isolating the complement of a subset produces a normal space when every subset of the
retained part is cut out by an ambient clopen set. -/
theorem normal_of_clopen_traces [TopologicalSpace Y]
    (htrace : ∀ S : Set Y, S ⊆ A → ∃ U : Set Y, IsClopen U ∧ U ∩ A = S) :
    NormalSpace (IsolateComplement A) := by
  constructor
  intro F G hF hG hd
  let f : Set Y := IsolateComplement.mk ⁻¹' F
  let g : Set Y := IsolateComplement.mk ⁻¹' G
  obtain ⟨C, hC, hCA⟩ := htrace (f ∩ A) inter_subset_right
  let U := (C \ closure g) ∪ (f \ A)
  let V := (Cᶜ \ closure f) ∪ (g \ A)
  have hUf : f ⊆ U := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      have hxC : x ∈ C ∩ A := hCA ▸ (show x ∈ f ∩ A from ⟨hx, hxA⟩)
      exact ⟨hxC.1, notMem_closure_of_isClosed hG hxA (disjoint_left.mp hd hx)⟩
    · exact Or.inr ⟨hx, hxA⟩
  have hVg : g ⊆ V := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      refine ⟨?_, notMem_closure_of_isClosed hF hxA (disjoint_left.mp hd.symm hx)⟩
      intro hxC
      have hxf : x ∈ f ∩ A := hCA ▸ (show x ∈ C ∩ A from ⟨hxC, hxA⟩)
      exact disjoint_left.mp hd hxf.1 hx
    · exact Or.inr ⟨hx, hxA⟩
  refine ⟨val ⁻¹' U, val ⁻¹' V,
    open_union_isolated (hC.2.sdiff isClosed_closure) disjoint_sdiff_left,
    open_union_isolated (hC.1.isOpen_compl.sdiff isClosed_closure) disjoint_sdiff_left,
    fun ⟨_⟩ hx => hUf hx, fun ⟨_⟩ hx => hVg hx, ?_⟩
  apply Disjoint.preimage
  apply disjoint_left.mpr
  rintro x (⟨hxC, hxg⟩ | ⟨hxf, -⟩) (⟨hxC', hxf'⟩ | ⟨hxg', -⟩)
  · exact hxC' hxC
  · exact hxg (subset_closure hxg')
  · exact hxf' (subset_closure hxf)
  · exact disjoint_left.mp hd hxf hxg'

end IsolateComplement

open IsolateComplement

/-- The image of any topological embedding of a normal-ambient ANR into a metric space is a
countable intersection of open sets. This is the necessity argument of Hanner's theorem. -/
theorem open_inter_eq_range {X Y : Type u} [TopologicalSpace X]
    [IsAbsoluteNeighborhoodRetract X] [MetricSpace Y] {e : X → Y} (he : IsEmbedding e) :
    ∃ V : ℕ → Set Y, (∀ n, IsOpen (V n)) ∧ (⋂ n, V n) = range e := by
  let j : X → IsolateComplement (range e) := fun x => ⟨e x⟩
  obtain ⟨U, r, hU, hjU, hr, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract _ j (closedEmbedding_into_modified he)
  let d (y : IsolateComplement (range e)) := dist (e (r y)) y.val
  have hd : ContinuousOn d U := continuous_dist.comp_continuousOn
    ((he.continuous.comp_continuousOn hr).prodMk continuous_val.continuousOn)
  let W (n : ℕ) : Set (IsolateComplement (range e)) := U ∩ {y | d y < 1 / (n + 1 : ℝ)}
  have hW (n : ℕ) : IsOpen (W n) := (continuousOn_open_iff hU).mp hd _ isOpen_Iio
  let V (n : ℕ) : Set Y := interior (IsolateComplement.mk ⁻¹' W n)
  refine ⟨V, fun _ => isOpen_interior, ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hlt (n : ℕ) : d ⟨x⟩ < 1 / (n + 1 : ℝ) :=
      (show IsolateComplement.mk x ∈ W n from
        interior_subset (s := IsolateComplement.mk ⁻¹' W n) (mem_iInter.mp hx n)).2
    have hz : d ⟨x⟩ = 0 := by
      by_contra! hne
      have hpos := lt_of_le_of_ne dist_nonneg hne.symm
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact (not_lt_of_ge hn.le) (hlt n)
    exact ⟨r ⟨x⟩, dist_eq_zero.mp hz⟩
  · rintro x ⟨a, rfl⟩
    refine mem_iInter.mpr fun n => (isOpen_iff _).mp (hW n) ⟨?_, mem_range_self a⟩
    change j a ∈ W n
    refine ⟨hjU (mem_range_self a), ?_⟩
    change d (j a) < 1 / (n + 1 : ℝ)
    simp only [d, hret, j, dist_self]
    positivity


section OpenIntersection

variable {Y : Type*} [MetricSpace Y]

private noncomputable def distanceFromComplement (V : Set Y) (x : Y) : ℝ := by
  classical
  exact if Vᶜ.Nonempty then infDist x Vᶜ else 1

private theorem continuous_distanceFromComplement (V : Set Y) :
    Continuous (distanceFromComplement V) := by
  classical
  unfold distanceFromComplement
  split
  · exact continuous_infDist_pt _
  · exact continuous_const

private theorem distanceFromComplement_ne_zero {V : Set Y} (hV : IsOpen V) (x : Y) :
    distanceFromComplement V x ≠ 0 ↔ x ∈ V := by
  classical
  unfold distanceFromComplement
  split_ifs with h
  · change (¬ infDist x Vᶜ = 0) ↔ x ∈ V
    rw [← mem_closure_iff_infDist_zero h, hV.isClosed_compl.closure_eq]
    simp
  · have heq : V = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact h ⟨y, hy⟩
    simp [heq]

/-- Realize an intersection of open sets as a closed reciprocal-distance graph in a product. -/
theorem completelyMetrizable_open_inter [CompleteSpace Y] (V : ℕ → Set Y)
    (hV : ∀ n, IsOpen (V n)) : IsCompletelyMetrizableSpace (⋂ n, V n : Set Y) := by
  let S : Set Y := ⋂ n, V n
  let d := distanceFromComplement ∘ V
  have hd (n : ℕ) (x : Y) : d n x ≠ 0 ↔ x ∈ V n :=
    distanceFromComplement_ne_zero (hV n) x
  have hnonzero (n : ℕ) (x : S) : d n x ≠ 0 := (hd n x).mpr (mem_iInter.mp x.property n)
  let f (x : S) : Y × (ℕ → ℝ) := (x, fun n => (d n x)⁻¹)
  have hf : Continuous f := continuous_subtype_val.prodMk (continuous_pi fun n =>
    ((continuous_distanceFromComplement (V n)).comp continuous_subtype_val).inv₀ (hnonzero n))
  refine IsClosedEmbedding.IsCompletelyMetrizableSpace (f := f) ⟨⟨?_, ?_⟩, ?_⟩
  · exact IsInducing.of_comp hf continuous_fst IsInducing.subtypeVal
  · exact fun x y h => Subtype.ext (congrArg Prod.fst h)
  · have hEq : range f = ⋂ n, {p : Y × (ℕ → ℝ) | d n p.1 * p.2 n = 1} := by
      apply Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        exact mem_iInter.mpr (fun n => mul_inv_cancel₀ (hnonzero n x))
      · intro p hp
        have hmul (n : ℕ) : d n p.1 * p.2 n = 1 := mem_iInter.mp hp n
        have hmem : p.1 ∈ S := mem_iInter.mpr fun n => (hd n p.1).mp (by
          intro hz
          simpa [hz] using hmul n)
        refine ⟨⟨p.1, hmem⟩, Prod.ext rfl (funext fun n => ?_)⟩
        change (d n p.1)⁻¹ = p.2 n
        calc
          _ = (d n p.1)⁻¹ * (d n p.1 * p.2 n) := by rw [hmul, mul_one]
          _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ ((hd n p.1).mpr (mem_iInter.mp hmem n)), one_mul]
    rw [hEq]
    exact isClosed_iInter fun n => isClosed_eq
      (((continuous_distanceFromComplement (V n)).comp continuous_fst).mul
        ((continuous_apply n).comp continuous_snd)) continuous_const

end OpenIntersection

/-- Complete metrizability follows from the normal-ambient ANR hypothesis. -/
theorem completelyMetrizable_of_anr (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] : IsCompletelyMetrizableSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  let e : X → UniformSpace.Completion X := fun x => x
  have he : IsEmbedding e := (UniformSpace.Completion.isUniformEmbedding_coe X).isEmbedding
  obtain ⟨V, hV, hEq⟩ := open_inter_eq_range he
  let : IsCompletelyMetrizableSpace (range e) := hEq ▸ completelyMetrizable_open_inter V hV
  exact he.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace


end BingBorsukCompleteANR

end

section

open Set Topology MeasureTheory
open scoped Function

namespace BingBorsukBooleanCube

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

/-- Every nonempty open neighborhood in a Boolean cube contains a cylinder specified by
finitely many coordinate values. -/
theorem finite_cylinder_subset {I : Type*} {U : Set (I → Bool)} (hU : IsOpen U)
    {x : I → Bool} (hx : x ∈ U) :
    ∃ F : Finset I, (F : Set I).pi (fun i => {x i}) ⊆ U := by
  have hnhds := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨F, T, hT, hsub⟩ := hnhds
  refine ⟨F, fun y hy => hsub fun i hi => ?_⟩
  have he : y i = x i := hy i hi
  rw [he]
  exact mem_of_mem_nhds (hT i)

/-- Every disjoint family of nonempty open sets in an arbitrary Boolean cube is countable.
Finite cylinders have positive fair-coin product measure. -/
theorem countable_of_disjoint_opens {I J : Type*} (U : J → Set (I → Bool))
    (hU : ∀ j, IsOpen (U j)) (hne : ∀ j, (U j).Nonempty)
    (hdisj : Pairwise (Disjoint on U)) : Countable J := by
  classical
  choose x hx using hne
  choose F hF using fun j => finite_cylinder_subset (hU j) (hx j)
  let C (j : J) : Set (I → Bool) := (F j : Set I).pi (fun i => {x j i})
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let β : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let : IsProbabilityMeasure β := inferInstanceAs (IsProbabilityMeasure
    (ProbabilityTheory.bernoulliMeasure true false p))
  let μ : Measure (I → Bool) := Measure.infinitePi (fun _ : I => β)
  have hCmeas (j : J) : MeasurableSet (C j) := MeasurableSet.pi
    (F j).countable_toSet (fun _ _ => measurableSet_singleton _)
  have hCdisj : Pairwise (Disjoint on C) := fun j k hjk =>
    (hdisj hjk).mono (hF j) (hF k)
  have hβ (b : Bool) : 0 < β {b} := by
    have hreal : 0 < β.real {b} := by
      rw [show β = ProbabilityTheory.bernoulliMeasure true false p from rfl,
        ProbabilityTheory.bernoulliMeasure_real_apply p (measurableSet_singleton _)]
      cases b <;> norm_num [p, unitInterval.symm]
    by_contra! hb
    have hz : β {b} = 0 := le_antisymm hb bot_le
    simp [measureReal_def, hz] at hreal
  have hpos (j : J) : 0 < μ (C j) := by
    dsimp [μ, C]
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hβ (x j i)).ne')
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hCmeas hCdisj
  have heq : {j : J | 0 < μ (C j)} = univ := eq_univ_of_forall hpos
  rw [heq] at hc
  exact countable_univ_iff.mp hc


end BingBorsukBooleanCube

end

section

open Set Topology TopologicalSpace

namespace BingBorsukNormalGlue

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X} {B : Set Y}

/-- Gluing two spaces along homeomorphic subspaces, with one summand represented by its
complement of the gluing locus. -/
def Glue (_h : B ≃ₜ A) := X ⊕ ↥(Bᶜ)

def left (h : B ≃ₜ A) : X → Glue h := Sum.inl

noncomputable def right (h : B ≃ₜ A) (y : Y) : Glue h := by
  classical
  exact if hy : y ∈ B then Sum.inl (h ⟨y, hy⟩).val else Sum.inr ⟨y, hy⟩

@[simp] theorem right_of_mem (h : B ≃ₜ A) {y : Y} (hy : y ∈ B) :
    right h y = left h (h ⟨y, hy⟩) := by
  classical
  simp [right, hy, left]
  rfl

@[simp] theorem right_of_notMem (h : B ≃ₜ A) {y : Y} (hy : y ∉ B) :
    right h y = (Sum.inr ⟨y, hy⟩ : Glue h) := by
  classical
  simp [right, hy]
  rfl

instance (h : B ≃ₜ A) : TopologicalSpace (Glue h) where
  IsOpen U := IsOpen (left h ⁻¹' U) ∧ IsOpen (right h ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, hU.2.inter hV.2⟩
  isOpen_sUnion S hS := by
    constructor <;> rw [preimage_sUnion] <;> apply isOpen_biUnion
    · exact fun U hU => (hS U hU).1
    · exact fun U hU => (hS U hU).2

theorem continuous_left (h : B ≃ₜ A) : Continuous (left h) :=
  continuous_def.mpr fun _ hU => hU.1

theorem continuous_right (h : B ≃ₜ A) : Continuous (right h) :=
  continuous_def.mpr fun _ hU => hU.2

private def combine (h : B ≃ₜ A) (U : Set X) (V : Set Y) : Set (Glue h) :=
  fun x => Sum.elim (· ∈ U) (fun y : ↥(Bᶜ) => y.val ∈ V) x

private theorem left_preimage_combine (h : B ≃ₜ A) (U : Set X) (V : Set Y) :
    left h ⁻¹' combine h U V = U := rfl

private theorem right_preimage_combine (h : B ≃ₜ A) (U : Set X) (V : Set Y)
    (htrace : ∀ b : B, (h b).val ∈ U ↔ b.val ∈ V) :
    right h ⁻¹' combine h U V = V := by
  ext y
  change right h y ∈ combine h U V ↔ y ∈ V
  by_cases hy : y ∈ B
  · rw [right_of_mem h hy]
    exact htrace ⟨y, hy⟩
  · rw [right_of_notMem h hy]
    rfl

private theorem isOpen_combine (h : B ≃ₜ A) {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (htrace : ∀ b : B, (h b).val ∈ U ↔ b.val ∈ V) :
    IsOpen (combine h U V) := by
  refine ⟨hU, ?_⟩
  rwa [right_preimage_combine h U V htrace]

/-- The left summand embeds as a closed subspace when the right gluing locus is closed. -/
theorem left_closedEmbedding (h : B ≃ₜ A) (hB : IsClosed B) :
    IsClosedEmbedding (left h) := by
  refine ⟨⟨⟨?_⟩, Sum.inl_injective⟩, ?_⟩
  · apply TopologicalSpace.ext
    funext U
    apply propext
    rw [isOpen_induced_iff]
    refine ⟨fun hU => ?_, ?_⟩
    · have htraceOpen : IsOpen ((fun b : B => (h b).val) ⁻¹' U) :=
        hU.preimage (continuous_subtype_val.comp h.continuous)
      obtain ⟨V, hV, htrace⟩ := isOpen_induced_iff.mp htraceOpen
      refine ⟨combine h U V, isOpen_combine h hU hV (fun b => ?_), left_preimage_combine h U V⟩
      exact (congrArg (fun S : Set B => b ∈ S) htrace).symm.to_iff
    · rintro ⟨V, hV, rfl⟩
      exact hV.1
  · refine ⟨⟨?_, ?_⟩⟩
    · have heq : left h ⁻¹' (range (left h))ᶜ = ∅ := by
        ext x
        simp
      rw [heq]
      exact isOpen_empty
    · have heq : right h ⁻¹' (range (left h))ᶜ = Bᶜ := by
        ext y
        change right h y ∉ range (left h) ↔ y ∉ B
        by_cases hy : y ∈ B
        · simp [hy]
        · rw [right_of_notMem h hy]
          refine ⟨fun _ => hy, fun _ ⟨x, he⟩ => ?_⟩
          change (Sum.inl x : X ⊕ ↥(Bᶜ)) = Sum.inr ⟨y, hy⟩ at he
          cases he
      rw [heq]
      exact hB.isOpen_compl

private theorem trim_subset {Z : Type*} {C H O : Set Z} (hs : H ⊆ O) :
    H ⊆ O \ (C \ H) := fun _ hx => ⟨hs hx, fun hx' => hx'.2 hx⟩

private theorem trim_trace {Z : Type*} {C H O : Set Z} (hs : H ⊆ O) {z : Z}
    (hz : z ∈ C) : z ∈ O \ (C \ H) ↔ z ∈ H :=
  ⟨fun hz' => not_not.mp fun hn => hz'.2 ⟨hz, hn⟩, fun hz' => trim_subset (C := C) hs hz'⟩

/-- A gluing of normal spaces along closed discrete subspaces remains normal. The assumptions
on subsets of each gluing locus express exactly the closed discreteness used in the proof. -/
theorem normal (h : B ≃ₜ A) [NormalSpace X] [NormalSpace Y]
    (hA : ∀ S : Set X, S ⊆ A → IsClosed S) (hB : ∀ S : Set Y, S ⊆ B → IsClosed S) :
    NormalSpace (Glue h) := by
  constructor
  intro F G hF hG hd
  let fX := left h ⁻¹' F
  let gX := left h ⁻¹' G
  let fY := right h ⁻¹' F
  let gY := right h ⁻¹' G
  obtain ⟨U₀, V₀, hU₀, hV₀, hfX, hgX, hdX⟩ := normal_separation
    (hF.preimage (continuous_left h)) (hG.preimage (continuous_left h)) (hd.preimage (left h))
  obtain ⟨U₁, V₁, hU₁, hV₁, hfY, hgY, hdY⟩ := normal_separation
    (hF.preimage (continuous_right h)) (hG.preimage (continuous_right h)) (hd.preimage (right h))
  let UX := U₀ \ (A \ fX)
  let VX := V₀ \ (A \ gX)
  let UY := U₁ \ (B \ fY)
  let VY := V₁ \ (B \ gY)
  have htraceF (b : B) : (h b).val ∈ UX ↔ b.val ∈ UY := by
    rw [show UX = U₀ \ (A \ fX) from rfl, show UY = U₁ \ (B \ fY) from rfl,
      trim_trace hfX (h b).property, trim_trace hfY b.property]
    change left h (h b) ∈ F ↔ right h b ∈ F
    rw [right_of_mem h b.property]
  have htraceG (b : B) : (h b).val ∈ VX ↔ b.val ∈ VY := by
    rw [show VX = V₀ \ (A \ gX) from rfl, show VY = V₁ \ (B \ gY) from rfl,
      trim_trace hgX (h b).property, trim_trace hgY b.property]
    change left h (h b) ∈ G ↔ right h b ∈ G
    rw [right_of_mem h b.property]
  refine ⟨combine h UX UY, combine h VX VY,
    isOpen_combine h (hU₀.sdiff (hA _ sdiff_subset)) (hU₁.sdiff (hB _ sdiff_subset)) htraceF,
    isOpen_combine h (hV₀.sdiff (hA _ sdiff_subset)) (hV₁.sdiff (hB _ sdiff_subset)) htraceG,
    ?_, ?_, ?_⟩
  · rintro (x | y) hx
    · exact trim_subset hfX (show left h x ∈ F from hx)
    · change y.val ∈ UY
      apply trim_subset hfY
      change right h y.val ∈ F
      rwa [right_of_notMem h y.property]
  · rintro (x | y) hx
    · exact trim_subset hgX (show left h x ∈ G from hx)
    · change y.val ∈ VY
      apply trim_subset hgY
      change right h y.val ∈ G
      rwa [right_of_notMem h y.property]
  · apply disjoint_left.mpr
    rintro (x | y) hx hy
    · exact disjoint_left.mp hdX hx.1 hy.1
    · exact disjoint_left.mp hdY hx.1 hy.1


end BingBorsukNormalGlue

end

section

open Set Topology TopologicalSpace Metric
open scoped Function

namespace BingBorsukSeparableANR

universe u

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

private noncomputable def point {I : Type*} (a : I) : Set I → Bool := by
  classical
  exact fun S => decide (a ∈ S)

private theorem point_mem_iff {I : Type*} (a : I) (S : Set I) :
    point a S = true ↔ a ∈ S := by
  classical
  simp [point]

private theorem point_embedding {I : Type*} [TopologicalSpace I] [DiscreteTopology I] :
    IsEmbedding (point (I := I)) := by
  have heq (a : I) : (point (I := I)) ⁻¹' {f | f {a} = true} = {a} := by
    ext b
    exact point_mem_iff b {a}
  refine ⟨⟨DiscreteTopology.eq_bot.trans ?_⟩, ?_⟩
  · symm
    apply eq_bot_of_singletons_open
    intro a
    have hopen : IsOpen {f : Set I → Bool | f {a} = true} := by
      change IsOpen ((fun f : Set I → Bool => f {a}) ⁻¹' ({true} : Set Bool))
      let coord : Set I := {a}
      exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply coord)
    exact ⟨_, hopen, heq a⟩
  · intro a b h
    have h' := congrArg (fun f : Set I → Bool => f {a}) h
    rw [(point_mem_iff a {a}).mpr rfl] at h'
    exact ((point_mem_iff b {a}).mp h'.symm).symm

private theorem modified_normal (I : Type*) :
    NormalSpace (BingBorsukCompleteANR.IsolateComplement (range (point (I := I)))) := by
  apply BingBorsukCompleteANR.IsolateComplement.normal_of_clopen_traces
  intro S hS
  let coord : Set I := {a | point a ∈ S}
  let C : Set (Set I → Bool) := {f | f coord = true}
  have hopen : IsOpen C := by
    change IsOpen ((fun f : Set I → Bool => f coord) ⁻¹' ({true} : Set Bool))
    exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply coord)
  refine ⟨C, ⟨isClosed_singleton.preimage (continuous_apply coord), hopen⟩, ?_⟩
  apply Subset.antisymm
  · rintro f ⟨hf, ⟨a, rfl⟩⟩
    exact (point_mem_iff a coord).mp hf
  · intro f hf
    obtain ⟨a, rfl⟩ := hS hf
    exact ⟨(point_mem_iff a coord).mpr hf, mem_range_self a⟩

private def Separated {X : Type*} [MetricSpace X] (ε : ℝ) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ε ≤ dist x y

private theorem closed_of_separated {X : Type*} [MetricSpace X] {ε : ℝ} {D : Set X}
    (hε : 0 < ε) (hD : Separated ε D) : IsClosed D := by
  apply isClosed_of_closure_subset
  intro x hx
  have hx' := Metric.mem_closure_iff.mp hx
  obtain ⟨y, hyD, hxy⟩ := hx' (ε / 3) (by positivity)
  by_cases hxy' : x = y
  · rwa [hxy']
  have hdist : 0 < dist x y := dist_pos.mpr hxy'
  obtain ⟨z, hzD, hzx⟩ := hx' (min (ε / 3) (dist x y)) (by positivity)
  have hzy : z ≠ y := fun h => (not_lt_of_ge (min_le_right _ _)) (h ▸ hzx)
  have hxy'' : dist y x < ε / 3 := dist_comm x y ▸ hxy
  have hbound := dist_triangle y x z
  have hlow := hD y hyD z hzD hzy.symm
  have hzx' := hzx.trans_le (min_le_left (ε / 3) (dist x y))
  exfalso
  linarith

private theorem discrete_of_separated {X : Type*} [MetricSpace X] {ε : ℝ} {D : Set X}
    (hε : 0 < ε) (hD : Separated ε D) : DiscreteTopology D := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have heq : (Subtype.val : D → X) ⁻¹' ball x.val ε = {x} := by
    ext y
    change dist y.val x.val < ε ↔ y = x
    constructor
    · intro hy
      apply Subtype.ext
      by_contra hne
      exact (not_lt_of_ge (hD y.val y.property x.val x.property hne)) hy
    · rintro rfl
      simpa using hε
  rw [← heq]
  exact isOpen_ball.preimage continuous_subtype_val

/-- Dowker's obstruction makes every uniformly separated subset of a metric normal-ambient
ANR countable. -/
theorem countable_of_separated_anr {X : Type u} [MetricSpace X]
    [IsAbsoluteNeighborhoodRetract X] {ε : ℝ} {D : Set X}
    (hε : 0 < ε) (hD : Separated ε D) : D.Countable := by
  let : DiscreteTopology D := discrete_of_separated hε hD
  let Z := BingBorsukCompleteANR.IsolateComplement (range (point (I := D)))
  let marked (d : D) : Z := ⟨point d⟩
  have hm : IsClosedEmbedding marked :=
    BingBorsukCompleteANR.IsolateComplement.closedEmbedding_into_modified point_embedding
  let B : Set Z := range marked
  let h : B ≃ₜ D := hm.isEmbedding.toHomeomorph.symm
  let : NormalSpace Z := modified_normal D
  let : DiscreteTopology B := h.isEmbedding.discreteTopology
  have hBclosed : ∀ S : Set Z, S ⊆ B → IsClosed S := by
    intro S hS
    have hEq : Subtype.val '' ((Subtype.val : B → Z) ⁻¹' S) = S := by
      ext z
      refine ⟨?_, fun hz => ⟨⟨z, hS hz⟩, hz, rfl⟩⟩
      rintro ⟨z', hz', rfl⟩
      exact hz'
    rw [← hEq]
    exact hm.isClosed_range.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  have hDclosed (S : Set X) (hS : S ⊆ D) : IsClosed S :=
    closed_of_separated hε (fun x hx y hy => hD x (hS hx) y (hS hy))
  let T := BingBorsukNormalGlue.Glue h
  let : NormalSpace T := BingBorsukNormalGlue.normal h hDclosed hBclosed
  let L := BingBorsukNormalGlue.left h
  let R := BingBorsukNormalGlue.right h
  have hleft : IsClosedEmbedding L := BingBorsukNormalGlue.left_closedEmbedding h hm.isClosed_range
  have hright : Continuous R := BingBorsukNormalGlue.continuous_right h
  have hmarked (d : D) : R (marked d) = L d := by
    change BingBorsukNormalGlue.right h (marked d) = BingBorsukNormalGlue.left h d
    rw [BingBorsukNormalGlue.right_of_mem h (mem_range_self d)]
    exact congrArg (fun a : D => L a.val) (hm.isEmbedding.toHomeomorph.symm_apply_apply d)
  obtain ⟨U, r, hU, hLU, hr, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract T L hleft
  let N (d : D) : Set Z := R ⁻¹' (U ∩ r ⁻¹' ball d.val (ε / 3))
  have hN (d : D) : IsOpen (N d) :=
    ((continuousOn_open_iff hU).mp hr _ isOpen_ball).preimage hright
  have hdN (d : D) : marked d ∈ N d := by
    change R (marked d) ∈ U ∩ r ⁻¹' ball d.val (ε / 3)
    rw [hmarked]
    refine ⟨hLU (mem_range_self d.val), ?_⟩
    change r (L d) ∈ ball d.val (ε / 3)
    rw [hret]
    exact mem_ball_self (by positivity)
  have hdN' (d e : D) (hne : d ≠ e) : Disjoint (N d) (N e) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h₁ : dist (r (R z)) d.val < ε / 3 := hz.2
    have h₂ : dist (r (R z)) e.val < ε / 3 := hz'.2
    have htri := dist_triangle d.val (r (R z)) e.val
    have hlow := hD d.val d.property e.val e.property (fun hval => hne (Subtype.ext hval))
    rw [dist_comm d.val (r (R z))] at htri
    linarith
  let W (d : D) := interior (BingBorsukCompleteANR.IsolateComplement.mk ⁻¹' N d)
  have hdW (d : D) : point d ∈ W d :=
    (BingBorsukCompleteANR.IsolateComplement.isOpen_iff _).mp (hN d)
      ⟨hdN d, mem_range_self d⟩
  have hpair : Pairwise (Disjoint on W) := fun d e hne =>
    ((hdN' d e hne).preimage _).mono interior_subset interior_subset
  exact Set.countable_coe_iff.mp (BingBorsukBooleanCube.countable_of_disjoint_opens W
    (fun _ => isOpen_interior) (fun d => ⟨point d, hdW d⟩) hpair)


private theorem exists_separated_net {X : Type*} [MetricSpace X] (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set X, Separated ε D ∧ ∀ x : X, ∃ y ∈ D, dist x y < ε := by
  let P : Set (Set X) := {D | Separated ε D}
  have hupper : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ U ∈ P, ∀ E ∈ c, E ⊆ U := by
    intro c hc hchain
    refine ⟨⋃ E ∈ c, E, ?_, fun E hE x hx => mem_iUnion₂.mpr ⟨E, hE, hx⟩⟩
    intro x hx y hy hxy
    obtain ⟨A, hAc, hAx⟩ := mem_iUnion₂.mp hx
    obtain ⟨B, hBc, hBy⟩ := mem_iUnion₂.mp hy
    rcases hchain.total hAc hBc with hAB | hBA
    · exact hc hBc x (hAB hAx) y hBy hxy
    · exact hc hAc x hAx y (hBA hBy) hxy
  obtain ⟨D, hD⟩ := zorn_subset P hupper
  refine ⟨D, hD.prop, fun x => ?_⟩
  by_contra! hn
  have hxD : x ∉ D := by
    intro hx
    have := hn x hx
    rw [dist_self] at this
    exact (not_le_of_gt hε) this
  have hmem : insert x D ∈ P := by
    intro y hy z hz hyz
    rcases mem_insert_iff.mp hy with rfl | hyD
    · rcases mem_insert_iff.mp hz with rfl | hzD
      · exact (hyz rfl).elim
      · exact hn z hzD
    · rcases mem_insert_iff.mp hz with rfl | hzD
      · rw [dist_comm]
        exact hn y hyD
      · exact hD.prop y hyD z hzD hyz
  exact hxD (hD.le_of_ge hmem (subset_insert x D) (mem_insert x D))

/-- The registered normal-ambient ANR assumption forces a metrizable space to be separable. -/
theorem separable_of_anr (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] : SeparableSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose D hD hnet using fun n => @exists_separated_net X _ (ε n) (hε n)
  refine ⟨⟨⋃ n, D n, countable_iUnion (fun n => countable_of_separated_anr (hε n) (hD n)), ?_⟩⟩
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨y, hy, hxy⟩ := hnet n x
  refine ⟨y, ?_, mem_iUnion.mpr ⟨n, hy⟩⟩
  rw [mem_ball, dist_comm]
  exact hxy.trans hn

/-- Metrizable ANRs for normal ambient spaces are Polish. -/
theorem polish_of_anr (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] : PolishSpace X := by
  let : IsCompletelyMetrizableSpace X := BingBorsukCompleteANR.completelyMetrizable_of_anr X
  let : SeparableSpace X := separable_of_anr X
  infer_instance


end BingBorsukSeparableANR

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/proofs/mo-355828.lean#L31-L3112 (via LTS Wiki)
-- === Brouwer.lean ===
/-
Adapted from harfe/fixed-point-theorems-lean4 for Lean 4.33.1.
https://github.com/harfe/fixed-point-theorems-lean4

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/


/-
# Brouwer fixed-point theorem

Kuhn's cubical Sperner lemma gives fixed points for continuous self-maps
of a cube. Homeomorphisms then extend the result to nonempty compact convex
sets in finite-dimensional real normed spaces.
-/

namespace MO355828Proof.Brouwer

/- ## Kuhn triangulation -/

section KuhnTriangulation

/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

/-- The vertices of the cube: functions from coordinates to grid positions.

This is `abbrev` (i.e. reducible) rather than `def` on purpose.  `G` is used purely as a
type synonym, and instance search only unfolds reducible definitions: with a plain `def`,
even the type of an application `v i` for `v : SC.G` cannot be computed during instance
resolution, so `DecidableEq SC.G` and `DecidablePred fun i => v1 i ≠ v2 i` both fail and
silently fall back to `Classical.propDecidable`. -/
abbrev G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

/- ### Decidability

The predicates above are `def`s, so instance search does not unfold them, and every one of
them quantifies only over finite types.  Rather than let `Classical.propDecidable` supply
the instances (which is what an unscoped `open Classical` used to do, silently), the genuine
decision procedures are given here; this is what keeps `Finset.card {J | is_face SC I J}`
and friends computable. -/

instance decidableRangeSubset {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (I : α → γ) (J : β → γ) : Decidable (Set.range I ⊆ Set.range J) :=
  decidable_of_iff (∀ a, ∃ b, J b = I a) (by simp [Set.range_subset_iff, Set.mem_range])

instance decidableSimplex (m : ℕ) (I : Fin (m+1) → SC.G) : Decidable (simplex SC m I) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableCompleteSimplex (m : ℕ) (I : Fin (m+1) → SC.G) :
    Decidable (complete_simplex SC m I) :=
  have : Decidable (Set.range (fun (i : Fin (m+1)) ↦ SC.RL (I i)) = {j : ℕ | j ≤ m}) :=
    decidable_of_iff ((∀ i, SC.RL (I i) ≤ m) ∧ ∀ c ≤ m, ∃ i, SC.RL (I i) = c) (by
      simp only [Set.ext_iff, Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun h c ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ h.1 i, fun hc ↦ h.2 c hc⟩,
        fun h ↦ ⟨fun i ↦ (h _).1 ⟨i, rfl⟩, fun c hc ↦ (h c).2 hc⟩⟩)
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableIsFace (I : Fin (n1+1) → SC.G) (J : Fin (SC.n+1) → SC.G) :
    Decidable (@is_face SC n1 I J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ Set.range I ⊆ Set.range J))

instance decidableIsBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@is_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (∃ J, @is_face SC n1 I J ∧ ∀ J', @is_face SC n1 I J' → J' = J))

instance decidableCompleteBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@complete_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (_ ∧ _))

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction a
  {
    intro k h1
    omega
  }
  {
    rename_i a ha
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      rcases h13 with h13 | h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    rcases h3 with h3 | h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  rcases h1 with h1 | h1
  assumption
  rcases h1 with h1 | h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  rcases h1 with h1 | h1
  left
  rcases h1 with h2 | h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  rcases h1 with h2 | h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end KuhnTriangulation

/- ## Cubical Sperner’s lemma -/

section CubicalSperner

section completeness

lemma complete_simplex_iff {SC} m I (hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, (c ≤ m) → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  -- the predicates are given explicitly so that the decidability instances of
  -- `handshake_1` can be resolved before unification determines them
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC (hn1 := hn1) v1]
  rw [← child_map_applied SC (hn1 := hn1) v2]
  rw [h1]
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

/-- The cube of one lower dimension obtained by fixing the last coordinate.

Reducible on purpose: `(child_cube SC).n` is definitionally `n1`, but instance search and
unification only unfold reducible definitions, so without this the index `n1` and the
projection `(child_cube SC).n` behave as two different naturals and every statement about
the child cube needs a type ascription to stay well typed. -/
abbrev child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction k
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    rename_i k hind
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              show j.1 < k
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end CubicalSperner

/- ## Fixed points in a cube -/

section UnitCube

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

-- genuinely noncomputable: the comparisons are on real numbers (`Real.decidableEq`)
noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

-- genuinely noncomputable: division of real numbers
noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

-- genuinely noncomputable: depends on `rl_point`
noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end UnitCube

/- ## Homeomorphisms of compact convex sets -/

/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

/- ## Brouwer’s fixed-point theorem -/

/-- Every continuous self-map of a nonempty compact convex set has a fixed point. -/
theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

/-- Brouwer's fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem brouwer_fixed_point_isFixedPt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using brouwer_fixed_point s hcvx hcmpct hne f

/-- The fixed-point set of a continuous self-map on a Brouwer domain is nonempty. -/
theorem brouwer_fixedPoints_nonempty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    (Function.fixedPoints f).Nonempty := by
  exact brouwer_fixed_point_isFixedPt s hcvx hcmpct hne f

/- ## The sphere is not a retract of the ball -/

open Metric

/-- The boundary inclusion of the unit sphere into the closed unit ball. -/
def unitSphereInclusion {V : Type*} [NormedAddCommGroup V] :
    C(sphere (0 : V) 1, closedBall (0 : V) 1) :=
  ⟨Set.inclusion sphere_subset_closedBall, continuous_subtype_val.subtype_mk _⟩

/-- A continuous retraction of the closed unit ball onto the sphere would give a
fixed point of its composite with the antipodal map, which is impossible. -/
theorem no_retraction_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ¬ ∃ r : C(closedBall (0 : V) 1, sphere (0 : V) 1),
      Function.LeftInverse r unitSphereInclusion := by
  rintro ⟨r, hr⟩
  let f : C(closedBall (0 : V) 1, closedBall (0 : V) 1) :=
    ⟨fun x => ⟨-(r x : V), mem_closedBall_zero_iff.mpr
      (by rw [norm_neg, norm_eq_of_mem_sphere (r x)])⟩,
      ((continuous_subtype_val.comp r.continuous).neg).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point _ (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) ⟨0, mem_closedBall_self zero_le_one⟩ f
  have hfix : -(r x : V) = (x : V) := congrArg Subtype.val hx
  have hnorm : ‖(x : V)‖ = 1 := by
    rw [← hfix, norm_neg, norm_eq_of_mem_sphere (r x)]
  let y : sphere (0 : V) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hry : r x = y := hr y
  have hneg : -(x : V) = (x : V) := by simpa only [hry] using hfix
  have hzero : (2 : ℝ) • (x : V) = 0 := by
    calc
      (2 : ℝ) • (x : V) = (x : V) + x := two_smul ℝ _
      _ = -(x : V) + x := congrArg (· + (x : V)) hneg.symm
      _ = 0 := neg_add_cancel _
  have hnormzero := congrArg norm hzero
  norm_num [norm_smul, hnorm] at hnormzero

open scoped unitInterval

private def radialProjection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    C(I × sphere (0 : V) 1, closedBall (0 : V) 1) :=
  ⟨fun p => ⟨(p.1 : ℝ) • (p.2 : V), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg p.1),
        norm_eq_of_mem_sphere p.2, mul_one]
      exact unitInterval.le_one p.1)⟩,
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

private theorem norm_radialProjection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : I) (x : sphere (0 : V) 1) : ‖(radialProjection (t, x) : V)‖ = (t : ℝ) := by
  change ‖(t : ℝ) • (x : V)‖ = (t : ℝ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg t),
    norm_eq_of_mem_sphere x, mul_one]

/-- The identity on the unit sphere of a finite-dimensional real normed space
is not nullhomotopic. A nullhomotopy would descend to a retraction of the ball. -/
theorem unit_sphere_id_not_nullhomotopic {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ¬ (ContinuousMap.id (sphere (0 : V) 1)).Nullhomotopic := by
  rintro ⟨basepoint, ⟨homotopy⟩⟩
  let reverse := homotopy.symm
  let q : C(I × sphere (0 : V) 1, closedBall (0 : V) 1) := radialProjection
  have surjective : Function.Surjective q := by
    intro z
    by_cases hz : (z : V) = 0
    · exact ⟨(0, basepoint), Subtype.ext (by
        change (0 : ℝ) • (basepoint : V) = (z : V)
        rw [zero_smul, hz])⟩
    · let t : I := ⟨‖(z : V)‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
      have hn : ‖(z : V)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let x : sphere (0 : V) 1 := ⟨‖(z : V)‖⁻¹ • (z : V), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hn])⟩
      exact ⟨(t, x), Subtype.ext (by
        change ‖(z : V)‖ • (‖(z : V)‖⁻¹ • (z : V)) = (z : V)
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul])⟩
  have quotient := Topology.IsQuotientMap.of_surjective_continuous surjective q.continuous
  have factors : Function.FactorsThrough reverse.toContinuousMap q := by
    rintro ⟨t, x⟩ ⟨u, y⟩ h
    have htu : t = u := Subtype.ext (by
      rw [← norm_radialProjection t x, ← norm_radialProjection u y]
      exact congrArg (fun p : closedBall (0 : V) 1 => ‖(p : V)‖) h)
    subst u
    by_cases ht : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht
      subst t
      change reverse (0, x) = reverse (0, y)
      rw [reverse.apply_zero, reverse.apply_zero]
      rfl
    · have hxy : (t : ℝ) • (x : V) = (t : ℝ) • (y : V) :=
        congrArg Subtype.val h
      have hs : x = y := Subtype.ext (by
        have hh := congrArg ((t : ℝ)⁻¹ • ·) hxy
        simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using hh)
      subst y
      rfl
  refine no_retraction_unit_ball ⟨quotient.lift reverse.toContinuousMap factors, ?_⟩
  intro x
  have hx : q (1, x) = unitSphereInclusion x := Subtype.ext (by
    change (1 : ℝ) • (x : V) = (x : V)
    exact one_smul ℝ _)
  rw [← hx]
  have h := congrArg (fun g : C(I × sphere (0 : V) 1, sphere (0 : V) 1) => g (1, x))
    (quotient.lift_comp reverse.toContinuousMap factors)
  exact h.trans (reverse.apply_one x)

end MO355828Proof.Brouwer

/- # Cancellation of families of paths -/

namespace BBPaths

open scoped unitInterval
open ContinuousMap

variable {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
variable {a b c : Y}

/-- Exchange the path parameter and the family parameter. -/
def exchange (f : C(A, Path a b)) : Path (ContinuousMap.const A a) (ContinuousMap.const A b) where
  toFun t := ⟨fun x => f x t, f.continuous.eval continuous_const⟩
  continuous_toFun := continuous_of_continuous_uncurry _ (by
    change Continuous (fun p : I × A => f p.2 p.1)
    exact (f.continuous.comp continuous_snd).eval continuous_fst)
  source' := ContinuousMap.ext (fun x => (f x).source)
  target' := ContinuousMap.ext (fun x => (f x).target)

noncomputable def join (f : C(A, Path a b)) (g : C(A, Path b c)) : C(A, Path a c) :=
  ⟨fun x => (f x).trans (g x), f.continuous.path_trans g.continuous⟩

theorem exchange_join (f : C(A, Path a b)) (g : C(A, Path b c)) :
    exchange (join f g) = (exchange f).trans (exchange g) := by
  apply Path.ext
  funext t
  apply ContinuousMap.ext
  intro x
  change ((f x).trans (g x)) t = ((exchange f).trans (exchange g)) t x
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

theorem unexchange [LocallyCompactSpace A] {f g : C(A, Path a b)}
    (h : (exchange f).Homotopic (exchange g)) : f.Homotopic g := by
  obtain ⟨H⟩ := h
  let F : I × A → Path a b := fun z => (H.eval z.1).map (continuous_eval_const z.2)
  have hc : Continuous F := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun p : (I × A) × I => H (p.1.1, p.2) p.1.2)
    exact (H.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).eval continuous_fst.snd
  refine ⟨{ toFun := F, continuous_toFun := hc,
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    apply Path.ext
    funext t
    change H.toHomotopy (0,t) x = f x t
    rw [H.toHomotopy.apply_zero]
    rfl
  · intro x
    apply Path.ext
    funext t
    change H.toHomotopy (1,t) x = g x t
    rw [H.toHomotopy.apply_one]
    rfl

theorem cancel [LocallyCompactSpace A] {f : C(A, Path a b)} {g : C(A, Path b c)}
    (hg : g.Nullhomotopic) (hf : (join f g).Nullhomotopic) : f.Nullhomotopic := by
  let s : C(A, Path c b) := ⟨fun x => (g x).symm, Path.continuous_symm.comp g.continuous⟩
  have hs : exchange s = (exchange g).symm := by rfl
  have hu : (join (join f g) s).Homotopic f := by
    apply unexchange
    rw [exchange_join,exchange_join,hs]
    exact (Path.Homotopic.trans_assoc _ _ _).trans
      (((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_symm _)).trans
       (Path.Homotopic.trans_refl _))
  obtain ⟨p,⟨F⟩⟩ := hf
  obtain ⟨q,⟨G⟩⟩ := hg
  refine ⟨p.trans q.symm, hu.symm.trans ⟨{
    toFun := fun z => (F z).trans (G z).symm
    continuous_toFun := F.continuous.path_trans (Path.continuous_symm.comp G.continuous)
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩⟩
  · rw [F.apply_zero, G.apply_zero]
    rfl
  · rw [F.apply_one, G.apply_one]
    rfl

end BBPaths

/- # Neighborhood extension for path spaces and homotopy extension -/

namespace BBPaths

open Topology Set
open scoped unitInterval

def Extensor (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ {T : Type} [MetricSpace T] {A : Set T}, IsClosed A → ∀ f : C(A, Y),
    ∃ (U : Set T) (_ : IsOpen U) (h : A ⊆ U) (F : C(U, Y)),
      ∀ x : A, F ⟨x.val, h x.property⟩ = f x

variable {T Y : Type} [MetricSpace T] [TopologicalSpace Y] {a b : Y} {A : Set T}

/-- Prescribe both ends on the entire cylinder before applying neighborhood extension.
Compactness of the parameter interval gives an open set of full fibers. -/
theorem cylinder (hy : Extensor Y) (ha : IsClosed A) (f : C(A,Path a b)) :
    ∃ (O : Set (T × I)) (U : Set T) (_ : IsOpen U) (_ : A ⊆ U)
      (G : C(O, Y)),
      (∀ x ∈ U, ∀ t : I, (x,t) ∈ O) ∧
      (∀ x : T, (x,(0 : I)) ∈ O) ∧
      (∀ x : T, ∀ h, G ⟨(x,0),h⟩ = a) ∧
      (∀ x : T, ∀ h, G ⟨(x,1),h⟩ = b) ∧
      (∀ x : A, ∀ t : I, ∀ h, G ⟨(x.val,t),h⟩ = f x t) := by
  classical
  let S : Set (T × I) := Prod.fst ⁻¹' A
  let L : Set (T × I) := Prod.snd ⁻¹' {0}
  let R : Set (T × I) := Prod.snd ⁻¹' {1}
  let D := S ∪ L ∪ R
  have hS : IsClosed S := ha.preimage continuous_fst
  have hL : IsClosed L := isClosed_singleton.preimage continuous_snd
  have hR : IsClosed R := isClosed_singleton.preimage continuous_snd
  let g : T × I → Y := fun z =>
    if h : z.1 ∈ A then f ⟨z.1,h⟩ z.2 else if z.2 = 0 then a else b
  have gl (x : T) : g (x,0) = a := by
    by_cases hx : x ∈ A <;> simp [g,hx]
  have gr (x : T) : g (x,1) = b := by
    by_cases hx : x ∈ A <;> simp [g,hx]
  have gs : ContinuousOn g S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hp : Continuous (fun z : S => (⟨z.val.1,z.property⟩ : A)) :=
      continuous_subtype_val.fst.subtype_mk _
    exact ((f.continuous.comp hp).eval continuous_subtype_val.snd).congr (fun z => by
      change f _ _ = g z.val
      rw [show g z.val = f ⟨z.val.1,z.property⟩ z.val.2 from dif_pos z.property])
  have glc : ContinuousOn g L := by
    apply (continuousOn_const (c := a)).congr
    rintro ⟨x,t⟩ (ht : t = 0)
    subst t
    exact gl x
  have grc : ContinuousOn g R := by
    apply (continuousOn_const (c := b)).congr
    rintro ⟨x,t⟩ (ht : t = 1)
    subst t
    exact gr x
  have gd : ContinuousOn g D :=
    (gs.union_of_isClosed glc hS hL).union_of_isClosed grc (hS.union hL) hR
  obtain ⟨O,ho,hdo,G,hg⟩ :=
    hy ((hS.union hL).union hR) ⟨_,gd.domRestrict⟩
  let U := (Prod.fst '' Oᶜ)ᶜ
  have hu : IsOpen U := (isClosedMap_fst_of_compactSpace _ ho.isClosed_compl).isOpen_compl
  have hau : A ⊆ U := by
    rintro _ hx ⟨⟨x,t⟩,hnt,rfl⟩
    exact hnt (hdo (Or.inl (Or.inl hx)))
  refine ⟨O,U,hu,hau,G,fun x hx t => ?_,fun x => hdo (Or.inl (Or.inr rfl)),
    fun x _ => ?_,fun x _ => ?_,fun x t _ => ?_⟩
  · by_contra h
    exact hx ⟨(x,t),h,rfl⟩
  · exact (hg ⟨(x,0),Or.inl (Or.inr rfl)⟩).trans (gl x)
  · exact (hg ⟨(x,1),Or.inr rfl⟩).trans (gr x)
  · exact (hg ⟨(x.val,t),Or.inl (Or.inl x.property)⟩).trans (show g (x.val,t) = f x t by
      simp [g,x.property])

theorem path_extensor (hy : Extensor Y) (a b : Y) : Extensor (Path a b) := by
  intro T _ A ha f
  obtain ⟨O,U,hu,hau,G,hfull,_,h0,h1,hf⟩ := cylinder hy ha f
  let F (x : U) : Path a b := {
    toFun t := G ⟨(x.val,t),hfull _ x.2 t⟩
    continuous_toFun := G.continuous.comp ((continuous_const.prodMk continuous_id).subtype_mk _)
    source' := h0 _ _
    target' := h1 _ _ }
  have hc : Continuous F := by
    apply Path.continuous_uncurry_iff.mp
    exact G.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _)
  exact ⟨U,hu,hau,⟨F,hc⟩,fun x => Path.ext (funext fun t => hf x t _)⟩

/-- A path family over a closed subspace extends to the entire space if we
allow its terminal point to vary off that subspace. -/
theorem extend_start (hy : Extensor Y) (ha : IsClosed A) (f : C(A,Path a b)) :
    ∃ H : C(T × I,Y), (∀ x, H (x,0) = a) ∧ (∀ x : A, ∀ t, H (x.val,t) = f x t) := by
  obtain ⟨O,U,hu,hau,G,hfull,hbase,h0,_,hf⟩ := cylinder hy ha f
  obtain ⟨g,hg0,hg1,hg⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl ha
    (disjoint_compl_left.mono_right hau)
  let k : T → I := fun x => ⟨g x,hg x⟩
  have hk : Continuous k := g.continuous.subtype_mk _
  have hk1 (x : A) : k x.val = 1 := Subtype.ext (hg1 x.property)
  let F : T × I → T × I := fun z => (z.1,k z.1 * z.2)
  have hc : Continuous F := continuous_fst.prodMk ((hk.comp continuous_fst).mul continuous_snd)
  have hmem (z : T × I) : F z ∈ O := by
    by_cases hx : z.1 ∈ U
    · exact hfull _ hx _
    · have hk0 : k z.1 = 0 := Subtype.ext (hg0 hx)
      simpa [F,hk0] using hbase z.1
  let H : C(T × I,Y) := ⟨fun z => G ⟨F z,hmem z⟩, G.continuous.comp (hc.subtype_mk _)⟩
  refine ⟨H,fun x => ?_,fun x t => ?_⟩
  · have heq : (⟨F (x,0),hmem (x,0)⟩ : O) = ⟨(x,0),hbase x⟩ := Subtype.ext (by simp [F])
    exact (congrArg G heq).trans (h0 _ _)
  · have heq : (⟨F (x.val,t),hmem (x.val,t)⟩ : O) =
        ⟨(x.val,t),hfull _ (hau x.property) t⟩ := Subtype.ext (by simp [F,hk1])
    exact (congrArg G heq).trans (hf x t _)

end BBPaths

/-
# A path-space gluing lemma

If maps on the union are nullhomotopic, a path family on the intersection
is the difference, up to homotopy, of path families on the two pieces.
-/

namespace BBPaths
open Set Topology
open scoped unitInterval

variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y]
variable {A D L : Set X}

/-- Some family of paths on D has an essential restriction to A.
We permit every pair of endpoints in the same target. -/
def Witness (Y : Type) [TopologicalSpace Y] (A D : Set X) : Prop :=
  ∃ (hAD : A ⊆ D) (a b : Y) (f : C(D, Path a b)),
    ¬ (f.comp (ContinuousMap.inclusion hAD)).Nullhomotopic

def TrivialOn (Y : Type) [TopologicalSpace Y] (W : Set X) : Prop :=
  ∀ ⦃K : Set X⦄, IsCompact K → K.Nonempty → K ⊆ W → ∀ f : C(K, Y), f.Nullhomotopic

theorem split_on_intersection (hY : Extensor Y)
    (hD : IsCompact D) (hL : IsCompact L) (hAD : A ⊆ D) (hAL : A ⊆ L)
    (hA : IsCompact A)
    (hn : ∀ f : C(↥(D ∪ L),Y), f.Nullhomotopic)
    (hd : ¬ Witness Y A D) (hl : ¬ Witness Y A L) :
    ¬ Witness Y A (D ∩ L) := by
  classical
  rintro ⟨hi,a,b,f,hf⟩
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  obtain ⟨H,H0,Hf⟩ := extend_start hY (hD.isClosed.inter hL.isClosed) f
  let g : X → Y := fun x => if x ∈ D then b else H (x,1)
  have gD (x : X) (hx : x ∈ D) : g x = b := if_pos hx
  have gL (x : X) (hx : x ∈ L) : g x = H (x,1) := by
    by_cases hd' : x ∈ D
    · rw [gD _ hd', Hf ⟨x,hd',hx⟩ 1, Path.target]
    · exact if_neg hd'
  have gcD : ContinuousOn g D := (continuousOn_const (c := b)).congr (fun x => gD x)
  have gcL : ContinuousOn g L :=
    (H.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.congr
      (fun x => gL x)
  let G : C(↥(D ∪ L),Y) :=
    ⟨_, (gcD.union_of_isClosed gcL hD.isClosed hL.isClosed).domRestrict⟩
  obtain ⟨c, ⟨K⟩⟩ := hn G
  let d (x : D) : Path b c := {
    toFun t := K (t,⟨x.val, Or.inl x.property⟩)
    continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
    source' := (K.apply_zero _).trans (gD _ x.property)
    target' := K.apply_one _ }
  have dc : Continuous d := by
    apply Path.continuous_uncurry_iff.mp
    exact K.continuous.comp (continuous_snd.prodMk
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
  let l₁ (x : L) : Path a (H (x.val,1)) := {
    toFun t := H (x.val,t)
    continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
    source' := H0 _
    target' := rfl }
  let l₂ (x : L) : Path (H (x.val,1)) c := {
    toFun t := K (t,⟨x.val, Or.inr x.property⟩)
    continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
    source' := (K.apply_zero _).trans (gL _ x.property)
    target' := K.apply_one _ }
  let l (x : L) : Path a c := (l₁ x).trans (l₂ x)
  have lc : Continuous l := by
    apply Path.continuous_uncurry_iff.mp
    refine Path.trans_continuous_family l₁ ?_ l₂ ?_
    · exact H.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · exact K.continuous.comp (continuous_snd.prodMk
        ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
  let dA := (⟨d,dc⟩ : C(D,Path b c)).comp (ContinuousMap.inclusion hAD)
  let lA := (⟨l,lc⟩ : C(L,Path a c)).comp (ContinuousMap.inclusion hAL)
  have hdA : dA.Nullhomotopic := by
    by_contra h
    exact hd ⟨hAD,b,c,⟨d,dc⟩,h⟩
  have hlA : lA.Nullhomotopic := by
    by_contra h
    exact hl ⟨hAL,a,c,⟨l,lc⟩,h⟩
  have hjoin : join (f.comp (ContinuousMap.inclusion hi)) dA = lA := by
    apply ContinuousMap.ext
    intro x
    apply Path.ext
    funext t
    change ((f ⟨x.val,hi x.property⟩).trans (d ⟨x.val,hAD x.property⟩)) t =
      ((l₁ ⟨x.val,hAL x.property⟩).trans (l₂ ⟨x.val,hAL x.property⟩)) t
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact (Hf ⟨x.val,hi x.property⟩ _).symm
    · rfl
  apply hf
  apply cancel hdA
  rwa [hjoin]

end BBPaths

/- # Minimal compact obstructions for full families of paths -/

namespace BBPaths

open Set Topology

variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y]

theorem minimal (hy : Extensor Y)
    {A K : Set X} (hK : IsCompact K) (hAK : A ⊆ K)
    (hobs : ¬ Witness Y A K) :
    ∃ D, IsCompact D ∧ A ⊆ D ∧ D ⊆ K ∧ ¬ Witness Y A D ∧
      ∀ E, IsCompact E → A ⊆ E → E ⊂ D → Witness Y A E := by
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/proofs/BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H1.lean#L67-L101 (via LTS Wiki)
  let S : Set (Set X) := {D | IsCompact D ∧ A ⊆ D ∧ D ⊆ K ∧ ¬ Witness Y A D}
  have hKS : K ∈ S := ⟨hK, hAK, Subset.rfl, hobs⟩
  have hlower : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ I ∈ S, ∀ E ∈ c, I ⊆ E := by
    intro c hcS hc hcn
    obtain ⟨B, hB⟩ := hcn
    let : Nonempty c := ⟨⟨B, hB⟩⟩
    let I : Set X := ⋂ E : c, (E : Set X)
    have hclosed (E : c) : IsClosed (E : Set X) := (hcS E.property).1.isClosed
    have hIclosed : IsClosed I := isClosed_iInter hclosed
    have hIK : I ⊆ K := (iInter_subset (fun E : c => (E : Set X)) ⟨B, hB⟩).trans
      (hcS hB).2.2.1
    have hAI : A ⊆ I := subset_iInter (fun E => (hcS E.property).2.1)
    refine ⟨I, ⟨hK.of_isClosed_subset hIclosed hIK, hAI, hIK, ?_⟩,
      fun E hE => iInter_subset (fun F : c => (F : Set X)) ⟨E, hE⟩⟩
    rintro ⟨hAI', a, b, f, hf⟩
    obtain ⟨U, hU, hIU, F, hF⟩ := path_extensor hy a b hIclosed f
    have hdirected : Directed (· ⊇ ·) (fun E : c => (E : Set X)) := by
      intro E E'
      rcases hc.total E.property E'.property with hEE' | hE'E
      · exact ⟨E, Subset.rfl, hEE'⟩
      · exact ⟨E', hE'E, Subset.rfl⟩
    have hKU : IsCompact (K \ U) := hK.diff hU
    have hempty : ((K \ U) ∩ ⋂ E : c, (E : Set X)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨-, hxU⟩, hxI⟩
      exact hxU (hIU hxI)
    obtain ⟨E, hE⟩ := hKU.elim_directed_family_closed _ hclosed hempty hdirected
    have hEU : (E : Set X) ⊆ U := by
      intro x hxE
      by_contra! hxU
      have hx : x ∈ (K \ U) ∩ (E : Set X) := ⟨⟨(hcS E.property).2.2.1 hxE, hxU⟩, hxE⟩
      simp only [hE, notMem_empty] at hx
    let hAE : A ⊆ (E : Set X) := (hcS E.property).2.1
    apply (hcS E.property).2.2.2

    refine ⟨hAE, a, b, F.comp (ContinuousMap.inclusion hEU), ?_⟩
    have heq : (F.comp (ContinuousMap.inclusion hEU)).comp (ContinuousMap.inclusion hAE) =
        f.comp (ContinuousMap.inclusion hAI') := by
      apply ContinuousMap.ext
      intro x
      exact hF ⟨x.val,hAI' x.property⟩
    rwa [heq]
  obtain ⟨D, -, hD⟩ := zorn_superset_nonempty S hlower K hKS
  have hd := hD.prop
  refine ⟨D, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, ?_⟩
  intro E hE hAE hED
  by_contra! hnot
  have hm : E ∈ S := ⟨hE, hAE, hED.subset.trans hd.2.2.1, hnot⟩
  exact hED.not_ge (hD.le_of_le hm hED.subset)

theorem carrier (hy : Extensor Y)
    {A W : Set X} (hA : IsCompact A) (hne : A.Nonempty) (hAW : A ⊆ W)
    {y z : Y} (f₀ : C(A, Path y z)) (hf₀ : ¬ f₀.Nullhomotopic)
    (hnull : (ContinuousMap.inclusion hAW).Nullhomotopic) :
    ∃ D, IsCompact D ∧ A ⊂ D ∧ D ⊆ W ∧ ¬ Witness Y A D ∧
      ∀ E, IsCompact E → A ⊆ E → E ⊂ D → Witness Y A E := by
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/proofs/BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H1.lean#L287-L305 (via LTS Wiki)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  obtain ⟨k, ⟨H⟩⟩ := hnull
  let H' (tx : unitInterval × A) : X := (H tx).val
  have hcont : Continuous H' := continuous_subtype_val.comp H.continuous
  let K : Set X := range H'
  have hK : IsCompact K := isCompact_range hcont
  have hAK : A ⊆ K := by
    intro x hx
    exact ⟨(0, ⟨x, hx⟩), congrArg Subtype.val (H.apply_zero ⟨x, hx⟩)⟩
  have hKW : K ⊆ W := by
    rintro _ ⟨tx, rfl⟩
    exact (H tx).property
  obtain ⟨a, ha⟩ := hne
  have hk : k.val ∈ K := ⟨(1, ⟨a, ha⟩), congrArg Subtype.val (H.apply_one ⟨a, ha⟩)⟩
  let G : (ContinuousMap.inclusion hAK).Homotopy (ContinuousMap.const A ⟨k.val, hk⟩) :=
    { toFun := fun tx => ⟨H' tx, mem_range_self tx⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun x => Subtype.ext (congrArg (fun w : W => w.val) (H.apply_zero x))
      map_one_left := fun x => Subtype.ext (congrArg (fun w : W => w.val) (H.apply_one x)) }

  have hno : ¬ Witness Y A K := by
    rintro ⟨hi,u,v,f,hf⟩
    exact hf ((show (ContinuousMap.inclusion hi).Nullhomotopic from ⟨_,⟨G⟩⟩).comp_right f)
  obtain ⟨D,hD,hAD,hDK,hn,hm⟩ := minimal hy hK hAK hno
  refine ⟨D,hD,ssubset_of_subset_not_subset hAD ?_,hDK.trans hKW,hn,hm⟩
  intro hDA
  exact hn ⟨hAD,y,z,f₀.comp (ContinuousMap.inclusion hDA),hf₀⟩

theorem null_precomp_homeo {S T Z : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace Z] (f : C(T,Z)) (e : S ≃ₜ T)
    (h : (f.comp (⟨e,e.continuous⟩ : C(S,T))).Nullhomotopic) : f.Nullhomotopic := by
  have h' := h.comp_left (⟨e.symm,e.symm.continuous⟩ : C(T,S))
  have heq : (f.comp (⟨e,e.continuous⟩ : C(S,T))).comp
      (⟨e.symm,e.symm.continuous⟩ : C(T,S)) = f := by
    apply ContinuousMap.ext
    intro t
    exact congrArg f (e.apply_symm_apply t)
  rwa [heq] at h'

theorem of_image (g : X ≃ₜ X) {A D : Set X}
    (h : Witness Y (g '' A) (g '' D)) : Witness Y A D := by
  obtain ⟨hi,a,b,f,hf⟩ := h
  have hAD : A ⊆ D := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hi (mem_image_of_mem g hx)
    exact g.injective he ▸ hy
  refine ⟨hAD,a,b,f.comp ⟨g.image D,(g.image D).continuous⟩,fun hn => hf ?_⟩
  exact null_precomp_homeo _ (g.image A) hn

theorem image_iff (g : X ≃ₜ X) {A D : Set X} :
    Witness Y (g '' A) (g '' D) ↔ Witness Y A D := by
  refine ⟨of_image g,fun h => ?_⟩
  apply of_image g.symm
  simpa only [image_image, Homeomorph.symm_apply_apply, image_id']

theorem transport {A B D M : Set X} (g : A ≃ₜ B)
    (hAD : A ⊆ D) (hDM : D ⊆ M) (hBM : B ⊆ M)
    (h : (ContinuousMap.inclusion (hAD.trans hDM)).Homotopic
      ((ContinuousMap.inclusion hBM).comp (⟨g,g.continuous⟩ : C(A,B))))
    (hd : ¬ Witness Y A D) : ¬ Witness Y B M := by
  rintro ⟨_,a,b,f,hf⟩
  apply hf
  apply null_precomp_homeo _ g
  have h0 : (f.comp (ContinuousMap.inclusion (hAD.trans hDM))).Nullhomotopic := by
    by_contra hn
    exact hd ⟨hAD,a,b,f.comp (ContinuousMap.inclusion hDM),hn⟩
  obtain ⟨p,hp⟩ := h0
  exact ⟨p,((ContinuousMap.Homotopic.refl f).comp h).symm.trans hp⟩

theorem rigidity {A D L W : Set X} (hy : Extensor Y) (ht : TrivialOn Y W)
    (hA : IsCompact A) (ha : A.Nonempty) (hAD : A ⊆ D) (hAL : A ⊆ L)
    (hD : IsCompact D) (hL : IsCompact L) (hd : D ⊆ W) (hl : L ⊆ W)
    (hnD : ¬ Witness Y A D) (hnL : ¬ Witness Y A L)
    (hm : ∀ F, IsCompact F → A ⊆ F → F ⊂ D → Witness Y A F) : D ⊆ L := by
  by_contra! hh
  have hp : D ∩ L ⊂ D :=
    ssubset_of_subset_not_subset inter_subset_left (fun h => hh (h.trans inter_subset_right))
  exact split_on_intersection hy hD hL hAD hAL hA
    (ht (hD.union hL) (ha.mono (hAD.trans subset_union_left)) (union_subset hd hl))
    hnD hnL (hm _ (hD.inter_right hL.isClosed) (subset_inter hAD hAL) hp)

end BBPaths

/- # Compact-carrier criterion retaining compactness of the transported anchor -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/proofs/BingBorsuk.bing_borsuk_conjecture.R1.H1.R1.H1.lean#L1355-L1453 (via LTS Wiki)
section

open Set Topology
open BingBorsukCompactOrbit BingBorsukControlledHomotopy

namespace BingBorsukCarrierOrbit


private theorem image_minimal {X : Type*} [TopologicalSpace X]
    {P : Set X → Set X → Prop} (g : X ≃ₜ X)
    (himage : ∀ {A D : Set X}, P (g '' A) (g '' D) ↔ P A D)
    {A D : Set X} (hmin : ∀ E, IsCompact E → A ⊆ E → E ⊂ D → P A E) :
    ∀ E, IsCompact E → g '' A ⊆ E → E ⊂ g '' D → P (g '' A) E := by
  intro E hE hAE hED
  have hpreA : A ⊆ g.symm '' E := by
    intro x hx
    exact ⟨g x, hAE (mem_image_of_mem g hx), g.symm_apply_apply x⟩
  have hpreD : g.symm '' E ⊂ D := by
    apply ssubset_of_subset_not_subset
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hED.subset hx
      simpa only [Homeomorph.symm_apply_apply]
    · intro h
      apply hED.not_ge
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, heq⟩ := h hx
      rwa [← heq, g.apply_symm_apply]
  have h := himage.mpr (hmin _ (hE.image g.symm.continuous) hpreA hpreD)
  simpa only [image_image, Homeomorph.apply_symm_apply, image_id'] using h

/-- The local rigidity of minimal carriers forces one to have nonempty
interior in a homogeneous second-countable Baire space. -/
theorem compact_carrier_has_interior {X E : Type*} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] [SecondCountableTopology X] [BaireSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (e : C(X, C)) (r : C → X)
    {U : Set C} (hU : IsOpen U) (hr : ContinuousOn r U)
    (heU : ∀ x, e x ∈ U) (hret : ∀ x, r (e x) = x)
    (htrans : ∀ p x : X, ∃ h : X ≃ₜ X, h p = x)
    (P : Set X → Set X → Prop)
    (himage : ∀ (g : X ≃ₜ X) {A D : Set X}, P (g '' A) (g '' D) ↔ P A D)
    (htransport : ∀ {A B D M : Set X} (g : A ≃ₜ B)
      (hAD : A ⊆ D) (hDM : D ⊆ M) (hBM : B ⊆ M),
      (ContinuousMap.inclusion (hAD.trans hDM)).Homotopic ((ContinuousMap.inclusion hBM).comp (⟨g,g.continuous⟩ : C(A,B))) →
      (¬ P A D) → ¬ P B M)
    {A D W : Set X} (hA : IsCompact A) (hnA : A.Nonempty) (hD : IsCompact D)
    (hAproper : A ⊂ D) (hW : IsOpen W) (hDW : D ⊆ W) (hnD : ¬ P A D)
    (hmin : ∀ S, IsCompact S → A ⊆ S → S ⊂ D → P A S)
    (hrigid : ∀ {B M L : Set X}, IsCompact B → B.Nonempty → B ⊆ M → B ⊆ L →
      IsCompact M → IsCompact L → M ⊆ W → L ⊆ W →
      ¬ P B M → ¬ P B L →
      (∀ S, IsCompact S → B ⊆ S → S ⊂ M → P B S) → M ⊆ L) :
    (interior D).Nonempty := by
  obtain ⟨hAD, p, hpD, hpA⟩ := ssubset_iff_exists.mp hAproper
  obtain ⟨O₀, B, hO₀, hB, hAO₀, hpB, hdisj⟩ :=
    normal_separation hA.isClosed isClosed_singleton (disjoint_singleton_right.mpr hpA)
  let O := O₀ ∩ W
  have hAO : A ⊆ O := subset_inter hAO₀ (hAD.trans hDW)
  obtain ⟨V, hV, hVinc, htrace⟩ :=
    exists_controlled_trace hC e r hU hr heU hret hA (hO₀.inter hW) hAO
  let pD : D := ⟨p, hpD⟩
  let j := ContinuousMap.inclusion hAD
  let S₁ : Set C(D, X) := {f | MapsTo f univ W}
  let S₂ : Set C(D, X) := (fun f : C(D, X) => f pD) ⁻¹' B
  let S₃ : Set C(D, X) := (fun f : C(D, X) => f.comp j) ⁻¹' V
  let S := S₁ ∩ (S₂ ∩ S₃)
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hS : IsOpen S :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hW).inter
      ((hB.preimage (continuous_eval_const pD)).inter (hV.preimage j.continuous_precomp))
  have hsid : restrictHomeomorph D (Homeomorph.refl X) ∈ S :=
    ⟨fun d _ => hDW d.property, hpB (mem_singleton p), hVinc⟩
  refine interior_nonempty_of_orbit_locally_stable hD (htrans p) S hS hsid ?_
  intro g hg
  have hgDW : g '' D ⊆ W := by
    rintro _ ⟨d, hd, rfl⟩
    exact hg.1 (mem_univ (⟨d, hd⟩ : D))
  have hgpB : g p ∈ B := hg.2.1
  obtain ⟨H, h0, h1, hHO⟩ := htrace ((restrictHomeomorph D g).comp j) hg.2.2
  let L := D ∪ range H
  have hL : IsCompact L := hD.union (isCompact_range H.continuous)
  have hLW : L ⊆ W := union_subset hDW (hHO.trans inter_subset_right)
  have hgAL : g '' A ⊆ L := by
    rintro _ ⟨a, ha, rfl⟩
    exact Or.inr ⟨(1, ⟨a, ha⟩), h1 ⟨a, ha⟩⟩
  have hnoL : ¬ P (g '' A) L := by
    apply htransport (g.image A) hAD subset_union_left hgAL _ hnD
    refine ⟨{
      toFun := fun ta => ⟨H ta, Or.inr (mem_range_self ta)⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun a => Subtype.ext (h0 a)
      map_one_left := fun a => Subtype.ext (h1 a) }⟩
  have hsub : g '' D ⊆ L :=
    hrigid (hA.image g.continuous) (hnA.image g) (image_mono hAD) hgAL (hD.image g.continuous) hL hgDW hLW
      (fun h => hnD ((himage g).mp h)) hnoL (image_minimal g (himage g) hmin)
  rcases hsub (mem_image_of_mem g hpD) with hDmem | htraceMem
  · exact hDmem
  · exact (Set.disjoint_left.mp hdisj (hHO htraceMem).1 hgpB).elim


end BingBorsukCarrierOrbit
end

/- # Descending the dimension obstruction by path spaces -/

namespace BBPaths

open Set Topology TopologicalSpace

def Quiet (X : Type) [MetricSpace X] (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ TrivialOn Y W

def NoPatch (X : Type) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsCompact D → ¬ (interior D).Nonempty

variable {X : Type} [MetricSpace X] [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X]

theorem descent (hnop : NoPatch X) {Y : Type} [TopologicalSpace Y]
    (hy : Extensor Y) (hw : Quiet X Y) (a b : Y) : Quiet X (Path a b) := by
  obtain ⟨W,hW,⟨x,hx⟩,ht⟩ := hw
  obtain ⟨V,hVW,hV,hnull⟩ :=
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1.locallyContractible_of_metrizable_anr
      X x W (hW.mem_nhds hx)
  refine ⟨interior V, isOpen_interior, ⟨x,mem_interior_iff_mem_nhds.mpr hV⟩,?_⟩
  intro A hA hne hAV f
  by_contra hf
  have hi : A ⊆ V := hAV.trans interior_subset
  obtain ⟨D,hD,hAD,hDW,hn,hm⟩ := carrier hy hA hne (hi.trans hVW) f hf
    (hnull.comp_left (ContinuousMap.inclusion hi))
  let _ : PolishSpace X := BingBorsukSeparableANR.polish_of_anr X
  obtain ⟨C,hC,e,he⟩ :=
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.exists_closedEmbedding_convex_lp x
  obtain ⟨U,r,hU,hrange,hr,hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract C e he
  exact hnop D hD (BingBorsukCarrierOrbit.compact_carrier_has_interior hC
    ⟨e,he.continuous⟩ r hU hr (fun y => hrange (mem_range_self y)) hret
    (fun p y => HomogeneousSpace.is_transitive p y) (Witness Y) (fun g => image_iff g)
    (fun g => transport g) hA hne hD hAD hW hDW hn hm (fun hb => rigidity hy ht hb))

end BBPaths

/- # Suspension descent through a compact quotient -/

namespace BBPaths

open Topology
open scoped unitInterval

variable {A B Y : Type} [TopologicalSpace A] [CompactSpace A]
  [TopologicalSpace B] [T2Space B] [TopologicalSpace Y]

/-- The suspension quotient is injective off the two poles. At a pole
only the space variable, and never the interval parameter, is lost. -/
theorem suspension (q : C(I × A, B)) (hs : Function.Surjective q)
    (lo hi : B) (hlo : ∀ x, q (0,x) = lo) (hhi : ∀ x, q (1,x) = hi)
    (hf : ∀ t u x y, q (t,x) = q (u,y) → t = u ∧ (t = 0 ∨ t = 1 ∨ x = y))
    (hn : ∀ a b : Y, ∀ f : C(A,Path a b), f.Nullhomotopic)
    (F : C(B,Y)) : F.Nullhomotopic := by
  let p : A → Path (F lo) (F hi) := fun x => {
    toFun := fun t => F (q (t,x))
    continuous_toFun := F.continuous.comp (q.continuous.comp
      (continuous_id.prodMk continuous_const))
    source' := congrArg F (hlo x)
    target' := congrArg F (hhi x) }
  have hp : Continuous p :=
    Path.continuous_uncurry_iff.mp (F.continuous.comp (q.continuous.comp continuous_swap))
  obtain ⟨p₀,⟨H⟩⟩ := hn (F lo) (F hi) ⟨p,hp⟩
  have hq := IsQuotientMap.of_surjective_continuous hs q.continuous
  let t₀ : C(I × A,I) := ⟨Prod.fst,continuous_fst⟩
  have ht₀ : Function.FactorsThrough t₀ q := by
    rintro ⟨t,x⟩ ⟨u,y⟩ he
    exact (hf t u x y he).1
  let τ := hq.lift t₀ ht₀
  have hτ (t : I) (x : A) : τ (q (t,x)) = t :=
    congrArg (fun g : C(I × A,I) => g (t,x)) (hq.lift_comp t₀ ht₀)
  let Q : C(I × I × A,I × B) := ⟨fun z => (z.1,q z.2),
    continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hsQ : Function.Surjective Q := by
    rintro ⟨r,z⟩
    obtain ⟨v,rfl⟩ := hs z
    exact ⟨(r,v),rfl⟩
  have hQ := IsQuotientMap.of_surjective_continuous hsQ Q.continuous
  let G : C(I × I × A,Y) :=
    ⟨fun z => H (z.1,z.2.2) z.2.1,
      (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).eval continuous_snd.fst⟩
  have hG : Function.FactorsThrough G Q := by
    rintro ⟨r,t,x⟩ ⟨s,u,y⟩ he
    have hrs : r = s := congrArg Prod.fst he
    obtain ⟨htu,hh⟩ := hf t u x y (congrArg Prod.snd he)
    subst s u
    change H (r,x) t = H (r,y) t
    rcases hh with rfl|rfl|rfl
    · rw [Path.source,Path.source]
    · rw [Path.target,Path.target]
    · rfl
  let K := hQ.lift G hG
  have hK (r t : I) (x : A) : K (r,q (t,x)) = H (r,x) t :=
    congrArg (fun g : C(I × I × A,Y) => g (r,t,x)) (hQ.lift_comp G hG)
  let F₁ : C(B,Y) := p₀.toContinuousMap.comp τ
  have h1 : F.Homotopic F₁ := by
    refine ⟨{ toContinuousMap := K
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro z
      obtain ⟨⟨t,x⟩,rfl⟩ := hs z
      change K (0,q (t,x)) = _
      rw [hK,H.apply_zero]
      rfl
    · intro z
      obtain ⟨⟨t,x⟩,rfl⟩ := hs z
      change K (1,q (t,x)) = p₀ (τ (q (t,x)))
      rw [hK,H.apply_one,hτ]
      rfl
  refine ⟨F lo,h1.trans (ContinuousMap.Homotopic.symm ⟨{
    toFun := fun z => p₀ (z.1 * τ z.2)
    continuous_toFun := p₀.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (τ.continuous.comp continuous_snd))).subtype_mk _)
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩)⟩
  · rw [zero_mul]
    exact p₀.source
  · rw [one_mul]
    rfl

end BBPaths

/- # Coordinates on a meridian of a product unit sphere -/

noncomputable section
namespace BBPaths

open scoped unitInterval
open Metric

def height (z : ℝ) : ℝ := max (-1) (min 1 z)
def radius (z : ℝ) : ℝ := min 1 (2 - |z|)
def pos (t : I) : ℝ := 4 * t.val - 2

theorem side_left {z : ℝ} (hz : z ≤ -1) :
    height z = -1 ∧ radius z = 2 + z := by
  unfold height radius
  rw [min_eq_right (show z ≤ 1 by linarith), max_eq_left hz,
    abs_of_nonpos (by linarith : z ≤ 0),sub_neg_eq_add,
    min_eq_right (by linarith : 2 + z ≤ 1)]
  exact ⟨rfl,rfl⟩

theorem side_right {z : ℝ} (hz : 1 ≤ z) :
    height z = 1 ∧ radius z = 2 - z := by
  unfold height radius
  rw [min_eq_left hz, max_eq_right (show (-1:ℝ) ≤ 1 by linarith),
    abs_of_nonneg (by linarith : 0 ≤ z),
    min_eq_right (by linarith : 2 - z ≤ 1)]
  exact ⟨rfl,rfl⟩

theorem side_mid {z : ℝ} (ha : -1 ≤ z) (hb : z ≤ 1) :
    height z = z ∧ radius z = 1 := by
  unfold height radius
  have h : |z| ≤ 1 := abs_le.mpr ⟨ha,hb⟩
  rw [min_eq_right hb,max_eq_right ha, min_eq_left (by linarith : 1 ≤ 2 - |z|)]
  exact ⟨rfl,rfl⟩

theorem coordinates (t : I) :
    0 ≤ radius (pos t) ∧ max |height (pos t)| (radius (pos t)) = 1 ∧
    height (pos t) * (2 - radius (pos t)) = pos t ∧
    (radius (pos t) = 0 → t = 0 ∨ t = 1) := by
  have ha : -2 ≤ pos t := by unfold pos; linarith [t.property.1]
  have hb : pos t ≤ 2 := by unfold pos; linarith [t.property.2]
  rcases le_total (pos t) (-1) with h|h
  · obtain ⟨hh,hr⟩ := side_left h
    rw [hh,hr,abs_neg,abs_one,max_eq_left (show 2 + pos t ≤ 1 by linarith)]
    refine ⟨by linarith,rfl,by ring,fun ht => Or.inl (Subtype.ext ?_)⟩
    change t.val = 0
    unfold pos at ht
    linarith
  rcases le_total 1 (pos t) with h'|h'
  · obtain ⟨hh,hr⟩ := side_right h'
    rw [hh,hr,abs_one,max_eq_left (show 2 - pos t ≤ 1 by linarith)]
    refine ⟨by linarith,rfl,by ring,fun ht => Or.inr (Subtype.ext ?_)⟩
    change t.val = 1
    unfold pos at ht
    linarith
  obtain ⟨hh,hr⟩ := side_mid h h'
  rw [hh,hr,max_eq_right (abs_le.mpr ⟨h,h'⟩)]
  exact ⟨zero_le_one,rfl,by ring, by simp⟩

theorem on_meridian (a r : ℝ) (hr : 0 ≤ r) (hm : max |a| r = 1) :
    ∃ t : I, height (pos t) = a ∧ radius (pos t) = r := by
  have ha : |a| ≤ 1 := (le_max_left _ _).trans_eq hm
  have hr' : r ≤ 1 := (le_max_right _ _).trans_eq hm
  have hpos : ∀ z : ℝ, -2 ≤ z → z ≤ 2 → ∃ t : I, pos t = z := by
    intro z hl hu
    refine ⟨⟨(z+2)/4,by constructor <;> linarith⟩,?_⟩
    change 4*((z+2)/4)-2 = z
    ring
  rcases le_total |a| r with h|h
  · rw [max_eq_right h] at hm
    subst r
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    obtain ⟨t,ht⟩ := hpos a (by linarith) (by linarith)
    refine ⟨t,?_⟩
    rw [ht]
    exact side_mid hl hu
  rw [max_eq_left h] at hm
  rcases le_total 0 a with h'|h'
  · rw [abs_of_nonneg h'] at hm
    obtain ⟨t,ht⟩ := hpos (2-r) (by linarith) (by linarith)
    refine ⟨t,?_⟩
    rw [ht,hm]
    obtain ⟨hh,hq⟩ := side_right (show 1 ≤ 2-r by linarith)
    exact ⟨hh,by linarith⟩
  rw [abs_of_nonpos h'] at hm
  obtain ⟨t,ht⟩ := hpos (r-2) (by linarith) (by linarith)
  refine ⟨t,?_⟩
  rw [ht,show a = -1 by linarith]
  obtain ⟨hh,hq⟩ := side_left (show r-2 ≤ -1 by linarith)
  exact ⟨hh,by linarith⟩

end BBPaths
end

/- # A sphere in the product norm is a suspension -/

noncomputable section
namespace BBPaths

open Metric NormedSpace
open scoped unitInterval

abbrev Sphere (E : Type) [NormedAddCommGroup E] := ↥(sphere (0 : E) 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scale_norm (t : I) (x : Sphere E) :
    ‖radius (pos t) • (x : E)‖ = radius (pos t) := by
  rw [norm_smul, Real.norm_of_nonneg (coordinates t).1, norm_eq_of_mem_sphere x,mul_one]

def sweep (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(I × Sphere E,Sphere (ℝ × E)) where
  toFun w := ⟨(height (pos w.1),radius (pos w.1) • (w.2 : E)),by
    rw [mem_sphere,dist_zero_right,Prod.norm_def, Real.norm_eq_abs, scale_norm]
    exact (coordinates w.1).2.1⟩
  continuous_toFun := by
    unfold height pos radius
    fun_prop

theorem sweep_fibers (t u : I) (x y : Sphere E)
    (h : sweep E (t,x) = sweep E (u,y)) :
    t = u ∧ (t = 0 ∨ t = 1 ∨ x = y) := by
  have hz : height (pos t) = height (pos u) := congrArg (fun v : Sphere (ℝ × E) => v.val.1) h
  have hs : radius (pos t) • x.val = radius (pos u) • y.val :=
    congrArg (fun v : Sphere (ℝ × E) => v.val.2) h
  have hr : radius (pos t) = radius (pos u) := by
    rw [← scale_norm t x, ← scale_norm u y,hs]
  have hd : pos t = pos u := by
    calc
      pos t = height (pos t) * (2 - radius (pos t)) := (coordinates t).2.2.1.symm
      _ = height (pos u) * (2 - radius (pos u)) := by rw [hz,hr]
      _ = pos u := (coordinates u).2.2.1
  have he : t = u := by unfold pos at hd; exact Subtype.ext (by linarith)
  subst u
  refine ⟨rfl,?_⟩
  by_cases h0 : radius (pos t) = 0
  · rcases (coordinates t).2.2.2 h0 with h1|h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr (Subtype.ext ?_))
  have hh := congrArg ((radius (pos t))⁻¹ • ·) hs
  simpa only [smul_smul, inv_mul_cancel₀ h0, one_smul] using hh

theorem sweep_surjective [Nontrivial E] : Function.Surjective (sweep E) := by
  rintro ⟨⟨a,w⟩,h⟩
  rw [mem_sphere,dist_zero_right,Prod.norm_def,Real.norm_eq_abs] at h
  obtain ⟨t,ht,hr⟩ := on_meridian a ‖w‖ (norm_nonneg _) h
  have hw : ∃ x : Sphere E, ‖w‖ • x.val = w := by
    by_cases h0 : w = 0
    · obtain ⟨v,hv⟩ := exists_norm_eq E (zero_le_one : (0:ℝ) ≤ 1)
      exact ⟨⟨v,by rwa [mem_sphere,dist_zero_right]⟩,by simp [h0]⟩
    refine ⟨⟨normalize w,by rw [mem_sphere,dist_zero_right,norm_normalize h0]⟩,
      norm_smul_normalize w⟩
  obtain ⟨x,hx⟩ := hw
  refine ⟨(t,x),Subtype.ext ?_⟩
  change (height (pos t),radius (pos t) • (x:E)) = (a,w)
  rw [ht,hr,hx]

theorem unit_suspension [Nontrivial E] [FiniteDimensional ℝ E]
    {Y : Type} [TopologicalSpace Y]
    (hn : ∀ a b : Y, ∀ f : C(Sphere E,Path a b), f.Nullhomotopic)
    (F : C(Sphere (ℝ × E),Y)) : F.Nullhomotopic := by
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨v,hv⟩ := exists_norm_eq E (zero_le_one : (0:ℝ) ≤ 1)
  let p : Sphere E := ⟨v,by rwa [mem_sphere,dist_zero_right]⟩
  apply suspension (sweep E) sweep_surjective (sweep E (0,p)) (sweep E (1,p))
    _ _ sweep_fibers hn F
  · intro x
    have h0 : radius (pos 0) = 0 := by norm_num [pos,radius]
    exact Subtype.ext (Prod.ext rfl (by
      change radius (pos 0) • x.val = radius (pos 0) • p.val
      rw [h0,zero_smul,zero_smul]))
  · intro x
    have h1 : radius (pos 1) = 0 := by norm_num [pos,radius]
    exact Subtype.ext (Prod.ext rfl (by
      change radius (pos 1) • x.val = radius (pos 1) • p.val
      rw [h1,zero_smul,zero_smul]))

end BBPaths
end

/- # An essential family forces a compact neighborhood -/

namespace BBPaths

open Set Metric Topology TopologicalSpace

variable {X : Type} [MetricSpace X]

theorem base_case (hnop : NoPatch X) {Y : Type} [TopologicalSpace Y]
    (hw : Quiet X Y) (f : C(Sphere ℝ,Y)) : f.Nullhomotopic := by
  classical
  obtain ⟨W,ho,⟨x,hx⟩,ht⟩ := hw
  have hne : ∃ y ∈ W, y ≠ x := by
    by_contra! he
    have hsub : W ⊆ {x} := fun y hy => mem_singleton_iff.mpr (he y hy)
    exact hnop _ isCompact_singleton ⟨x,mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (ho.mem_nhds hx) hsub)⟩
  obtain ⟨y,hy,hyx⟩ := hne
  let K : Set X := {x,y}
  have hk : K.Finite := (finite_singleton _).insert _
  let _ : Finite K := hk
  have hs : sphere (0:ℝ) 1 = {-1,1} := by
    rw [Real.sphere_eq_pair _ zero_le_one,zero_sub,zero_add]
  let _ : Finite (Sphere ℝ) := (show (sphere (0:ℝ) 1).Finite by
    rw [hs]; exact (finite_singleton _).insert _)
  let l : Sphere ℝ := ⟨-1,by rw [hs]; simp⟩
  let r : Sphere ℝ := ⟨1,by rw [hs]; simp⟩
  let i : C(Sphere ℝ,K) := ⟨fun z => if z.val = -1 then ⟨x,by simp [K]⟩
    else ⟨y,by simp [K]⟩,continuous_of_discreteTopology⟩
  let p : C(K,Sphere ℝ) :=
    ⟨fun z => if z.val = x then l else r,continuous_of_discreteTopology⟩
  have hp : (f.comp p).comp i = f := by
    apply ContinuousMap.ext
    rintro ⟨a,ha⟩
    rw [hs,mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · simp [ContinuousMap.comp_apply,p,i,l]
    · have hn : (1:ℝ) ≠ -1 := by norm_num
      simp [ContinuousMap.comp_apply,p,i,hn,hyx,r]
  rw [← hp]
  exact (ht hk.isCompact ⟨x,by simp [K]⟩
    (insert_subset hx (singleton_subset_iff.mpr hy)) (f.comp p)).comp_left i

variable [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X]

/-- The sphere model is chosen before the target. This permits the target to
be a space of paths with arbitrary (possibly different) endpoints. -/
theorem all_spheres (hnop : NoPatch X) (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : Nontrivial E),
      n + 1 ≤ Module.finrank ℝ E ∧
      ∀ (Y : Type) [TopologicalSpace Y], Extensor Y → Quiet X Y →
        ∀ f : C(Sphere E,Y), f.Nullhomotopic := by
  induction n with
  | zero =>
    refine ⟨ℝ,inferInstance,inferInstance,inferInstance,inferInstance,by simp,?_⟩
    intro Y _ _ hw f
    exact base_case hnop hw f
  | succ n ih =>
    obtain ⟨E,hg,he,hf,hn,hr,ih⟩ := ih
    refine ⟨ℝ × E,inferInstance,inferInstance,inferInstance,inferInstance,?_,?_⟩
    · rw [Module.finrank_prod,Module.finrank_self]
      omega
    intro Y _ hy hw f
    exact unit_suspension (fun a b => ih _ (path_extensor hy a b)
      (descent hnop hy hw a b)) f

end BBPaths

/- # Finite covering dimension gives the initial sphere target -/

noncomputable section
namespace BBPaths

open Set Metric NormedSpace Topology TopologicalSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def inclSphere (E : Type) [NormedAddCommGroup E] : C(Sphere E,E) :=
  ⟨Subtype.val,continuous_subtype_val⟩

omit [NormedSpace ℝ E] in
theorem sphere_ne_zero (x : Sphere E) : inclSphere E x ≠ 0 := by
  intro he
  change x.val = 0 at he
  have ht : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
  rw [he,norm_zero] at ht
  exact zero_ne_one ht

def radial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C({x : E // x ≠ 0},Sphere E) :=
  ⟨fun x => ⟨normalize x.val,by rw [mem_sphere,dist_zero_right,norm_normalize x.property]⟩,
    (((continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul
      continuous_subtype_val).subtype_mk _)⟩

theorem radial_ret (x : Sphere E) : radial E ⟨inclSphere E x,sphere_ne_zero x⟩ = x :=
  Subtype.ext (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x))

variable [FiniteDimensional ℝ E]

theorem sphere_extensor : Extensor (Sphere E) := by
  let _ : TietzeExtension.{0,0} E := TietzeExtension.of_tvs ℝ
  intro T _ A ha f
  obtain ⟨F,hF⟩ := ((inclSphere E).comp f).exists_restrict_eq ha
  have he (x : A) : F x.val = inclSphere E (f x) := congrArg (fun g : C(A,E) => g x) hF
  let U := {t : T | F t ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun F.continuous continuous_const
  have hau : A ⊆ U := by
    intro x hx
    change F x ≠ 0
    exact fun heq => sphere_ne_zero (f ⟨x,hx⟩) ((he ⟨x,hx⟩).symm.trans heq)
  let g : C(U,{x : E // x ≠ 0}) := ⟨fun x => ⟨F x.val,x.property⟩,
    (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨U,hu,hau,(radial E).comp g,fun x => ?_⟩
  exact (congrArg (radial E) (show g ⟨x.val,hau x.property⟩ =
    ⟨inclSphere E (f x),sphere_ne_zero (f x)⟩ from Subtype.ext (he x))).trans
      (radial_ret (f x))

theorem initial_sphere {X : Type} [MetricSpace X] [Nonempty X]
    [IsAbsoluteNeighborhoodRetract X] {n : ℕ} (hd : HasLebesgueCoveringDimensionLE X n)
    (hr : n + 1 ≤ Module.finrank ℝ E) : Quiet X (Sphere E) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V,hVx,hV,hnull⟩ :=
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1.locallyContractible_of_metrizable_anr
      X x univ (Filter.univ_mem)
  refine ⟨interior V,isOpen_interior,⟨x,mem_interior_iff_mem_nhds.mpr hV⟩,?_⟩
  intro K hK hne hKV f
  obtain ⟨G,hG⟩ := BingBorsukCoverDimension.homotopic_to_restriction hd hr
    (inclSphere E) sphere_ne_zero (radial E) radial_ret hK hne f
  have hn : (G.comp (⟨Subtype.val,continuous_subtype_val⟩ : C(K,X))).Nullhomotopic :=
    (hnull.comp_left (ContinuousMap.inclusion (hKV.trans interior_subset))).comp_right
      (G.comp (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(univ : Set X),X)))
  obtain ⟨c,hc⟩ := hn
  exact ⟨c,hG.trans hc⟩

end BBPaths
end

/- # Automatic local compactness for the Bing–Borsuk hypotheses -/

namespace BBPaths
open Set Topology TopologicalSpace

variable {X : Type} [TopologicalSpace X] [IsAbsoluteNeighborhoodRetract X]

/-- A total retraction off its neighborhood is part of the pinned definition. -/
theorem inhabited_of_anr (X : Type) [TopologicalSpace X] [IsAbsoluteNeighborhoodRetract X] :
    Nonempty X := by
  rcases isEmpty_or_nonempty X with h|h
  · let e : X → Unit := fun _ => ()
    have he : IsClosedEmbedding e :=
      Continuous.isClosedEmbedding continuous_const (fun x => isEmptyElim x)
    obtain ⟨_,r,_⟩ := IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract Unit e he
    exact ⟨r ()⟩
  · exact h

variable [MetrizableSpace X] [HomogeneousSpace X]

/-- In every finite dimension a homogeneous metrizable ANR, in the pinned
sense, has a compact subset with nonempty interior. -/
theorem compact_neighborhood {n : ℕ} (hd : HasLebesgueCoveringDimensionLE X n) :
    ∃ D : Set X, IsCompact D ∧ (interior D).Nonempty := by
  let _ : MetricSpace X := metrizableSpaceMetric X
  let _ : Nonempty X := inhabited_of_anr X
  by_contra h
  have hn : NoPatch X := fun D hD hi => h ⟨D,hD,hi⟩
  obtain ⟨E,g,e,d,w,hr,hf⟩ := all_spheres hn n
  exact MO355828Proof.Brouwer.unit_sphere_id_not_nullhomotopic
    (hf (Sphere E) sphere_extensor (initial_sphere hd hr) (.id _))

theorem locally_compact {n : ℕ} (hd : HasLebesgueCoveringDimensionLE X n) :
    LocallyCompactSpace X := by
  obtain ⟨K,hK,hi⟩ := compact_neighborhood hd
  exact OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1.locallyCompact_of_one_compact_neighborhood
    hK hi

end BBPaths

namespace BBScope

open Topology TopologicalSpace Set Filter
open scoped unitInterval

variable {X : Type} [TopologicalSpace X]

/-- The neighborhood-domain version of the metric ANR hypothesis. -/
def MetricANR (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [MetrizableSpace Y] (e : X → Y),
    IsClosedEmbedding e → ∃ U : Set Y, IsOpen U ∧
      ∃ (h : range e ⊆ U) (r : C(U, X)), ∀ x, r ⟨e x, h (mem_range_self x)⟩ = x

theorem metric_of_normal [IsAbsoluteNeighborhoodRetract X] : MetricANR X := by
  intro Y _ _ e he
  obtain ⟨U,r,ho,hi,hc,hr⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract Y e he
  exact ⟨U,ho,hi,⟨_, hc.domRestrict⟩,hr⟩

/-- Any copy in a Tietze extension space with a neighborhood retraction suffices. -/
theorem normal_of_tietze {E : Type} [TopologicalSpace E] [TietzeExtension.{0,0} E]
    (j : C(X, E)) (r : E → X) {U : Set E}
    (ho : IsOpen U) (hi : range j ⊆ U) (hc : ContinuousOn r U)
    (hr : ∀ x, r (j x) = x) : IsAbsoluteNeighborhoodRetract X := by
  constructor
  intro Y _ _ e he
  obtain ⟨g,hg⟩ := j.exists_extension' he
  have hge (x : X) : g (e x) = j x := congrFun hg x
  refine ⟨g ⁻¹' U, r ∘ g, ho.preimage g.continuous, ?_,
    hc.comp g.continuous.continuousOn (fun _ hx => hx), ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact show g (e x) ∈ U by rw [hge]; exact hi (mem_range_self x)
  · intro x
    exact (congrArg r (hge x)).trans (hr x)

theorem normal_anr_of_enr {m : ℕ} (e : C(X, Fin m → ℝ))
    (r : (Fin m → ℝ) → X) {U : Set (Fin m → ℝ)}
    (ho : IsOpen U) (he : range e ⊆ U) (hr : ContinuousOn r U)
    (h : ∀ x, r (e x) = x) : IsAbsoluteNeighborhoodRetract X :=
  normal_of_tietze e r ho he hr h

theorem locallyClosed_range [LocallyCompactSpace X] {E : Type} [TopologicalSpace E]
    [T2Space E] {e : X → E} (he : IsEmbedding e) : IsLocallyClosed (range e) := by
  apply ((isLocallyClosed_tfae (range e)).out 0 3).mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨V,hV,heV⟩ := he.isInducing.isOpen_iff.mp (isOpen_interior (s := K))
  have hxV : e x ∈ V := show x ∈ e ⁻¹' V by
    rw [heV]; exact mem_interior_iff_mem_nhds.mpr hx
  have hsub : V ∩ range e ⊆ e '' K := by
    rintro _ ⟨hy,y,rfl⟩
    exact ⟨y,interior_subset (heV ▸ (show y ∈ e ⁻¹' V from hy)),rfl⟩
  exact ⟨V, hxV, hV, hV.inter_closure.trans
    ((closure_minimal hsub (hK.image he.continuous).isClosed).trans (image_subset_range _ _))⟩

/-- This direction includes all nonempty compact metrizable spaces. -/
theorem normal_of_metric [MetrizableSpace X] [SeparableSpace X] [LocallyCompactSpace X]
    [Nonempty X] (hm : MetricANR X) : IsAbsoluteNeighborhoodRetract X := by
  classical
  let _ := metrizableSpaceMetric X
  obtain ⟨f,hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let j : X → ℕ → ℝ := fun x i => f x i
  have hj : IsEmbedding j :=
    (IsEmbedding.piMap (fun _ : ℕ => (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : I → ℝ)))).comp hf
  obtain ⟨U,F,hU,hF,hUF⟩ := locallyClosed_range hj
  have hjU (x : X) : j x ∈ U := by
    have hx : j x ∈ range j := mem_range_self x
    rw [hUF] at hx
    exact hx.1
  let i : X → U := Set.codRestrict j U hjU
  have hi : IsClosedEmbedding i := by
    refine ⟨hj.codRestrict _ _, ?_⟩
    have heq : range i = Subtype.val ⁻¹' F := by
      ext u
      constructor
      · rintro ⟨x,rfl⟩
        have hx : j x ∈ range j := mem_range_self x
        rw [hUF] at hx
        exact hx.2
      · intro hu
        have hu' : u.val ∈ range j := by rw [hUF]; exact ⟨u.property, hu⟩
        obtain ⟨x,hx⟩ := hu'
        exact ⟨x,Subtype.ext hx⟩
    rw [heq]
    exact hF.preimage continuous_subtype_val
  obtain ⟨V,hV,hjV,g,hg⟩ := hm U i hi
  let S := (Subtype.val : U → ℕ → ℝ) '' V
  have hS : IsOpen S := hU.isOpenMap_subtype_val _ hV
  have hsU : S ⊆ U := by rintro _ ⟨u,_,rfl⟩; exact u.2
  let k : S → V := fun z => ⟨⟨z.val, hsU z.2⟩, by
    obtain ⟨u,hu,heq⟩ := z.property
    exact (show u = ⟨z.val, hsU z.2⟩ from Subtype.ext heq) ▸ hu⟩
  have hk : Continuous k := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let r : (ℕ → ℝ) → X := fun z => if hz : z ∈ S then g (k ⟨z,hz⟩) else Classical.arbitrary X
  have hmem (x : X) : j x ∈ S := ⟨i x,hjV (mem_range_self x),rfl⟩
  refine normal_of_tietze ⟨j,hj.continuous⟩ r hS (range_subset_iff.mpr hmem) ?_ ?_
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (g.continuous.comp hk).congr (fun z => by simp [r,z.property])
  · intro x
    change r (j x) = x
    rw [show r (j x) = g (k ⟨j x,hmem x⟩) by simp [r,hmem]]
    exact hg x

theorem compact_iff [MetrizableSpace X] [CompactSpace X] [Nonempty X] :
    IsAbsoluteNeighborhoodRetract X ↔ MetricANR X := by
  let _ := metrizableSpaceMetric X
  exact ⟨fun _ => metric_of_normal, normal_of_metric⟩

end BBScope

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R3.H1 := by
  intro n X _ _ _ hd
  constructor
  · intro h
    let _ : PolishSpace X := BingBorsukSeparableANR.polish_of_anr X
    exact ⟨BBPaths.inhabited_of_anr X, BBPaths.locally_compact hd, inferInstance,
      BBScope.metric_of_normal⟩
  · rintro ⟨_,_,_,ha⟩
    exact BBScope.normal_of_metric ha
