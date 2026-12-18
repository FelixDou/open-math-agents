import FormalConjectures.Wikipedia.BingBorsuk
import Mathlib

/-!
# Bing–Borsuk via locally compact separable metric ANRs

H1 compares the two domains in every finite dimension, including the
nonempty condition forced by the total map in the pinned ANR class.
H2 asks for just one Euclidean patch in the usual locally compact
separable metric setting. It uses a retraction defined on the open
neighborhood, and quantifies only over metrizable ambient spaces.

See Halverson and Repovš, The Bing–Borsuk and the Busemann conjectures,
Sections 1–3, and google-deepmind/formal-conjectures PR 7476.
-/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R3

open Topology TopologicalSpace Set

/-- Comparison at a finite upper bound on dimension. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] [HomogeneousSpace X],
    HasLebesgueCoveringDimensionLE X n →
    (IsAbsoluteNeighborhoodRetract X ↔
      Nonempty X ∧ LocallyCompactSpace X ∧ SeparableSpace X ∧
      ∀ (Y : Type) [TopologicalSpace Y] [MetrizableSpace Y] (e : X → Y),
        IsClosedEmbedding e → ∃ U : Set Y, IsOpen U ∧
          ∃ (h : range e ⊆ U) (r : C(U, X)), ∀ x : X, r ⟨e x, h (mem_range_self x)⟩ = x)

/-- The geometric question on the classical domain. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] [Nonempty X]
    [LocallyCompactSpace X] [SeparableSpace X] [HomogeneousSpace X],
    (∀ (Y : Type) [TopologicalSpace Y] [MetrizableSpace Y] (e : X → Y),
      IsClosedEmbedding e → ∃ U : Set Y, IsOpen U ∧
        ∃ (h : range e ⊆ U) (r : C(U, X)), ∀ x : X, r ⟨e x, h (mem_range_self x)⟩ = x) →
    HasLebesgueCoveringDimensionEq X n →
    ∃ e : OpenPartialHomeomorph X (Fin n → ℝ), e.source.Nonempty

/-- Translate a single chart by homogeneity. -/
theorem main : H1 → H2 → type_of% @BingBorsuk.bing_borsuk_conjecture := by
  intro hdom hpatch n X _ _ _ ha hd
  obtain ⟨hne,hl,hs,hm⟩ := (hdom n X hd.1).mp ha
  obtain ⟨e,y,hy⟩ := hpatch n X hm hd
  choose t ht using fun x : X => HomogeneousSpace.is_transitive x y
  let c := fun x => (t x).toOpenPartialHomeomorph.trans e
  exact ⟨{ atlas := range c, chartAt := c
           mem_chart_source := fun x => by simp [c, ht x, hy]
           chart_mem_atlas := fun x => ⟨x, rfl⟩ }⟩

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R3
