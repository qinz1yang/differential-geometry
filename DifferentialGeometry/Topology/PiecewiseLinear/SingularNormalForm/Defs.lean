/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

def HasPLNormalDoubleCrossingAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (P : Set E) (B : Set F)
    (y : F) : Prop :=
  (y ∈ B ∧ ∃ M : Set F, HasPLBoundaryDoubleCrossingAt f P M y) ∨
    (y ∉ B ∧ HasPLDoubleCrossingAt f P y)

theorem HasPLNormalDoubleCrossingAt.postcomp_openPartialHomeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {f : E → F} {P : Set E} {B : Set F} {y : F}
    (h : HasPLNormalDoubleCrossingAt f P B y) (e : OpenPartialHomeomorph F F)
    (he : IsPiecewiseAffineOn e e.source) (hf : MapsTo f P e.source) (hy : y ∈ e.source) :
    HasPLNormalDoubleCrossingAt (e ∘ f) P (e '' (e.source ∩ B)) (e y) := by
  rcases h with ⟨hyB, M, hcross⟩ | ⟨hyB, hcross⟩
  · refine Or.inl ⟨⟨y, ⟨hy, hyB⟩, rfl⟩, e '' (e.source ∩ M), ?_⟩
    exact hcross.postcomp_openPartialHomeomorph e he hf
  · refine Or.inr ⟨?_, hcross.postcomp_openPartialHomeomorph e he hf⟩
    rintro ⟨z, ⟨hz, hzB⟩, hzy⟩
    exact hyB ((e.injOn hz hy hzy) ▸ hzB)

namespace SingularTwoCell

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

def HasTriangulatedDoublePointSet (D : SingularTwoCell M) (BdM : Set M) : Prop :=
  ∃ (P : Set M) (T : PLPiece 3 M P)
    (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.ambientDim))),
    G.faces.Finite ∧ G.faces ⊆ T.piece.complex.faces ∧
      IsCombinatorialManifoldWithBoundary 1 G ∧
        T.piece.map '' G.space = doublePointSet D D.domain ∧
          T.piece.map '' (boundaryComplex 1 G).space = doublePointSet D D.domain ∩ BdM

def HasNormalDoubleCrossings (D : SingularTwoCell M) (BdM : Set M) : Prop :=
  ∀ y ∈ doublePointSet D D.domain,
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
        (e '' (e.source ∩ BdM)) (e y)

variable {D : SingularTwoCell M}

theorem locallyInjective_mono (hD : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn D U)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : Q ⊆ D.domain) :
    ∀ x ∈ Q, ∃ U ∈ 𝓝[Q] x, InjOn D U := by
  intro x hx
  obtain ⟨U, hU, hinj⟩ := hD x (hQ hx)
  exact ⟨U, nhdsWithin_mono x hQ hU, hinj⟩

theorem fiber_le_two_mono (hD : ∀ y, (D.domain ∩ D ⁻¹' {y}).encard ≤ 2)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : Q ⊆ D.domain) (y : M) :
    (Q ∩ D ⁻¹' {y}).encard ≤ 2 :=
  (encard_le_encard (inter_subset_inter hQ Subset.rfl)).trans (hD y)

end SingularTwoCell

end DifferentialGeometry.Topology.PiecewiseLinear
