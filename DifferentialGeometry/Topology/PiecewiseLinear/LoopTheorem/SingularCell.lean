/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.LoopSpace.FreeLoopConjugacy
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexCollisionPairs
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexTriangulation

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace SingularTwoCell

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem isPLSphere_frontier (D : SingularTwoCell M) : IsPLSphere 1 (frontier D.domain) :=
  D.isPLBall_domain.isPLSphere_frontier

theorem range_boundary_restrict (D : SingularTwoCell M)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P) (hPD : P ⊆ D.domain) :
    Set.range (D.restrict hP hPD).boundary = D '' frontier P := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end SingularTwoCell

namespace NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem boundaryLoop_range (S : NormalSystem E) :
    Set.range (fun θ => (S.boundaryLoop θ : E)) = S.loopComplex.space := by
  rw [S.loop_space]
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    change (S.boundaryLoop θ : E) ∈ _
    rw [S.boundaryLoop_eq θ]
    exact ⟨S.boundaryParam θ, (S.boundaryParam θ).property, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨θ, hθ⟩ := S.boundaryParam.surjective ⟨x, hx⟩
    refine ⟨θ, ?_⟩
    change (S.boundaryLoop θ : E) = _
    rw [S.boundaryLoop_eq θ]
    exact congrArg (simplicialMap S.sourceComplex S.vertexMap)
      (congrArg Subtype.val hθ)

open Classical in
theorem manifold_space (S : NormalSystem E) :
    S.manifoldComplex.space = (derivedNeighborhood S.ambientComplex S.imageComplex).space :=
  S.neighborhood.space_eq

open Classical in
theorem complexity_eq_zero_iff_isNonsingular (S : NormalSystem E) :
    S.complexity = 0 ↔ S.IsNonsingular := by
  let _ : Finite S.sourceComplex.faces := S.finite_source.to_subtype
  exact simplicialComplexity_eq_zero_iff_injOn_simplicialMap
    S.sourceComplex S.imageComplex S.vertexMap S.source_faces_map

open Classical in
theorem singularMap_mapsTo_image (S : NormalSystem E) :
    MapsTo S.singularMap S.sourceComplex.space S.imageComplex.space :=
  simplicialMap_mapsTo S.sourceComplex S.imageComplex S.vertexMap S.source_faces_map

open Classical in
theorem image_faces_subset_manifoldComplex (S : NormalSystem E) :
    S.imageComplex.faces ⊆ S.manifoldComplex.faces :=
  S.neighborhood.faces_subset

open Classical in
theorem image_space_subset_manifoldComplex (S : NormalSystem E) :
    S.imageComplex.space ⊆ S.manifoldComplex.space := by
  exact space_mono_of_faces_subset S.image_faces_subset_manifoldComplex

open Classical in
theorem image_space_subset_regularNeighborhood (S : NormalSystem E) :
    S.imageComplex.space ⊆
      (derivedNeighborhood S.ambientComplex S.imageComplex).space := by
  let _ : Finite S.ambientComplex.faces := S.finite_ambient.to_subtype
  exact subcomplex_space_subset_derivedNeighborhood S.image_faces_subset_ambient

open Classical in
theorem singularMap_mapsTo_manifoldComplex (S : NormalSystem E) :
    MapsTo S.singularMap S.sourceComplex.space S.manifoldComplex.space :=
  S.singularMap_mapsTo_image.mono_right S.image_space_subset_manifoldComplex

open Classical in
theorem manifoldComplex_faces_finite (S : NormalSystem E) : S.manifoldComplex.faces.Finite :=
  S.neighborhood.finite_faces

open Classical in
theorem boundaryComplex_faces_finite (S : NormalSystem E) : S.boundaryComplex.faces.Finite := by
  let _ : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
  exact PiecewiseLinear.boundaryComplex_faces_finite 3 S.manifoldComplex

open Classical in
theorem boundaryNeighborhood_faces_finite (S : NormalSystem E) :
    S.boundaryNeighborhood.faces.Finite := by
  let _ : Finite S.boundaryComplex.faces := S.boundaryComplex_faces_finite.to_subtype
  exact derivedNeighborhood_faces_finite S.boundaryComplex S.loopComplex

open Classical in
noncomputable def imageStrongDeformationRetract [FiniteDimensional ℝ E]
    (S : NormalSystem E) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      (derivedNeighborhoodSubcomplex S.ambientComplex S.imageComplex) := by
  let _ : Finite S.ambientComplex.faces := S.finite_ambient.to_subtype
  exact derivedNeighborhoodStrongDeformationRetract S.image_faces_subset_ambient

open Classical in
noncomputable def imageFundamentalGroupInclusionEquiv [FiniteDimensional ℝ E]
    (S : NormalSystem E)
    (x : derivedNeighborhoodSubcomplex S.ambientComplex S.imageComplex) :
    FundamentalGroup (derivedNeighborhoodSubcomplex S.ambientComplex S.imageComplex) x ≃*
      FundamentalGroup (derivedNeighborhoodSpace S.ambientComplex S.imageComplex) x.1 := by
  let _ : Finite S.ambientComplex.faces := S.finite_ambient.to_subtype
  exact derivedNeighborhoodFundamentalGroupInclusionEquiv
    (K := S.ambientComplex) (L := S.imageComplex)
    S.image_faces_subset_ambient x

open Classical in
noncomputable def loopStrongDeformationRetract [FiniteDimensional ℝ E]
    (S : NormalSystem E) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      (derivedNeighborhoodSubcomplex S.boundaryComplex S.loopComplex) := by
  let _ : Finite S.boundaryComplex.faces := S.boundaryComplex_faces_finite.to_subtype
  exact derivedNeighborhoodStrongDeformationRetract S.loop_faces_subset_boundary

open Classical in
noncomputable def loopFundamentalGroupInclusionEquiv [FiniteDimensional ℝ E]
    (S : NormalSystem E)
    (x : derivedNeighborhoodSubcomplex S.boundaryComplex S.loopComplex) :
    FundamentalGroup (derivedNeighborhoodSubcomplex S.boundaryComplex S.loopComplex) x ≃*
      FundamentalGroup (derivedNeighborhoodSpace S.boundaryComplex S.loopComplex) x.1 := by
  let _ : Finite S.boundaryComplex.faces := S.boundaryComplex_faces_finite.to_subtype
  exact derivedNeighborhoodFundamentalGroupInclusionEquiv
    (K := S.boundaryComplex) (L := S.loopComplex)
    S.loop_faces_subset_boundary x

open Classical in
theorem loopConjugacyClass_eq_of_connector (S : NormalSystem E)
    (q : Path S.basepoint (S.boundaryLoop 0)) :
    normalSystemLoopConjugacyClass S.basepoint S.boundaryLoop q =
      S.loopConjugacyClass := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact loopRepresentativeAlong_isConj q S.connector S.boundaryBasedLoop

open Classical in
theorem loopConjugacyClass_disjoint_normal (S : NormalSystem E) :
    Disjoint S.loopConjugacyClass.carrier (S.normalSubgroup : Set _) := by
  let _ : S.normalSubgroup.Normal := S.normal
  rcases conjugacyClass_subset_or_disjoint_normal
    S.loopConjugacyClass S.normalSubgroup with hsub | hdis
  · exact (S.loopClass_avoids_normal
      ((conjugacyClassMeets_iff_carrier_subset
        S.loopConjugacyClass S.normalSubgroup).mpr hsub)).elim
  · exact hdis

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
