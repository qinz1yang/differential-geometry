/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.LoopSpace.FreeLoopConjugacy
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexCollisionPairs
public import DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexTriangulation

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

structure SingularTwoCell (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] where
  domain : Set (EuclideanSpace ℝ (Fin 2))
  isPLBall_domain : IsPLBall 2 domain
  toFun : EuclideanSpace ℝ (Fin 2) → M
  isPLOn : IsPLOn 2 3 toFun domain

instance {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    CoeFun (SingularTwoCell M) (fun _ => EuclideanSpace ℝ (Fin 2) → M) :=
  ⟨SingularTwoCell.toFun⟩


namespace SingularTwoCell

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

@[expose] def restrict (D : SingularTwoCell M) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPLBall 2 P) (hPD : P ⊆ D.domain) : SingularTwoCell M where
  domain := P
  isPLBall_domain := hP
  toFun := D
  isPLOn := D.isPLOn.mono_of_isPolyhedron hP.isPolyhedron hPD

@[simp]
theorem restrict_domain (D : SingularTwoCell M) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPLBall 2 P) (hPD : P ⊆ D.domain) :
    (D.restrict hP hPD).domain = P :=
  rfl

@[simp]
theorem restrict_apply (D : SingularTwoCell M) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPLBall 2 P) (hPD : P ⊆ D.domain) (x : EuclideanSpace ℝ (Fin 2)) :
    D.restrict hP hPD x = D x :=
  rfl

theorem continuousOn (D : SingularTwoCell M) : ContinuousOn D D.domain :=
  fun x hx => (D.isPLOn x hx).continuousWithinAt

theorem frontier_subset_domain (D : SingularTwoCell M) : frontier D.domain ⊆ D.domain := by
  have hclosed : IsClosed D.domain := D.isPLBall_domain.isPolyhedron.isCompact.isClosed
  simpa only [hclosed.closure_eq] using
    (frontier_subset_closure : frontier D.domain ⊆ closure D.domain)

@[expose] def boundary (D : SingularTwoCell M) : C(frontier D.domain, M) where
  toFun x := D x
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.mp
      (D.continuousOn.mono D.frontier_subset_domain)

@[simp]
theorem boundary_apply (D : SingularTwoCell M) (x : frontier D.domain) :
    D.boundary x = D x :=
  rfl

@[expose] def IsNonsingular (D : SingularTwoCell M) : Prop :=
  InjOn D D.domain

theorem isNonsingular_iff (D : SingularTwoCell M) :
    D.IsNonsingular ↔ InjOn D D.domain :=
  Iff.rfl

theorem restrict_isNonsingular_iff (D : SingularTwoCell M)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P) (hPD : P ⊆ D.domain) :
    (D.restrict hP hPD).IsNonsingular ↔ InjOn D P :=
  Iff.rfl

end SingularTwoCell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
@[expose] noncomputable def normalSystemManifoldComplex
    {K L : Geometry.SimplicialComplex ℝ E} (T : DerivedNeighborhoodTriangulation K L) :
    Geometry.SimplicialComplex ℝ E :=
  T.complex

open Classical in
@[expose] noncomputable def normalSystemBoundaryComplex
    {K L : Geometry.SimplicialComplex ℝ E} (T : DerivedNeighborhoodTriangulation K L) :
    Geometry.SimplicialComplex ℝ E :=
  boundaryComplex 3 (normalSystemManifoldComplex T)

open Classical in
@[expose] noncomputable def normalSystemBoundaryNeighborhood
    {K L : Geometry.SimplicialComplex ℝ E} (T : DerivedNeighborhoodTriangulation K L)
    (C : Geometry.SimplicialComplex ℝ E) : Geometry.SimplicialComplex ℝ E :=
  derivedNeighborhood (normalSystemBoundaryComplex T) C

open Classical in
noncomputable abbrev normalSystemBoundaryNeighborhoodSpace
    {K L : Geometry.SimplicialComplex ℝ E} (T : DerivedNeighborhoodTriangulation K L)
    (C : Geometry.SimplicialComplex ℝ E) :=
  (normalSystemBoundaryNeighborhood T C).space

open Classical in
@[expose] noncomputable def normalSystemLoopConjugacyClass
    {Y : Type*} [TopologicalSpace Y] (x : Y) (γ : freeLoop Y) (q : Path x (γ 0)) :
    ConjClasses (FundamentalGroup Y x) :=
  ConjClasses.mk (loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0)))

open Classical in
structure NormalSystem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ambientComplex : Geometry.SimplicialComplex ℝ E
  imageComplex : Geometry.SimplicialComplex ℝ E
  loopComplex : Geometry.SimplicialComplex ℝ E
  sourceComplex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))
  finite_ambient : ambientComplex.faces.Finite
  finite_source : sourceComplex.faces.Finite
  source_isPLBall : IsPLBall 2 sourceComplex.space
  vertexMap : EuclideanSpace ℝ (Fin 2) → E
  source_faces_map : ∀ s ∈ sourceComplex.faces, s.image vertexMap ∈ imageComplex.faces
  image_space : imageComplex.space = simplicialMap sourceComplex vertexMap '' sourceComplex.space
  image_faces_subset_ambient : imageComplex.faces ⊆ ambientComplex.faces
  neighborhood : DerivedNeighborhoodTriangulation ambientComplex imageComplex
  isManifold : IsCombinatorialManifoldWithBoundary 3
    (normalSystemManifoldComplex neighborhood)
  loop_space : loopComplex.space =
    simplicialMap sourceComplex vertexMap '' frontier sourceComplex.space
  loop_faces_subset_boundary : loopComplex.faces ⊆
    (normalSystemBoundaryComplex neighborhood).faces
  image_inter_boundary : imageComplex.space ∩
    (normalSystemBoundaryComplex neighborhood).space = loopComplex.space
  basepoint : normalSystemBoundaryNeighborhoodSpace neighborhood loopComplex
  boundaryLoop : freeLoop
    (normalSystemBoundaryNeighborhoodSpace neighborhood loopComplex)
  boundaryParam : loopCircle ≃ₜ frontier sourceComplex.space
  boundaryLoop_eq : ∀ θ, (boundaryLoop θ : E) =
    simplicialMap sourceComplex vertexMap (boundaryParam θ)
  connector : Path basepoint (boundaryLoop 0)
  normalSubgroup : Subgroup (FundamentalGroup
    (normalSystemBoundaryNeighborhoodSpace neighborhood loopComplex) basepoint)
  normal : normalSubgroup.Normal
  loopClass_avoids_normal : ¬conjugacyClassMeets
    (normalSystemLoopConjugacyClass basepoint boundaryLoop connector) normalSubgroup

namespace NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
@[expose] noncomputable def manifoldComplex (S : NormalSystem E) : Geometry.SimplicialComplex ℝ E :=
  normalSystemManifoldComplex S.neighborhood

open Classical in
@[expose] noncomputable def boundaryComplex (S : NormalSystem E) : Geometry.SimplicialComplex ℝ E :=
  normalSystemBoundaryComplex S.neighborhood

open Classical in
@[expose] noncomputable def boundaryNeighborhood (S : NormalSystem E) :
    Geometry.SimplicialComplex ℝ E :=
  normalSystemBoundaryNeighborhood S.neighborhood S.loopComplex

open Classical in
noncomputable abbrev boundaryNeighborhoodSpace (S : NormalSystem E) :=
  normalSystemBoundaryNeighborhoodSpace S.neighborhood S.loopComplex

open Classical in
@[expose] noncomputable def singularMap (S : NormalSystem E) : EuclideanSpace ℝ (Fin 2) → E :=
  simplicialMap S.sourceComplex S.vertexMap

@[expose] def boundaryBasedLoop (S : NormalSystem E) : basedCircleLoop (S.boundaryLoop 0) :=
  ⟨S.boundaryLoop, rfl⟩

open Classical in
@[expose] noncomputable def loopRepresentative (S : NormalSystem E) :
    FundamentalGroup S.boundaryNeighborhoodSpace S.basepoint :=
  loopRepresentativeAlong S.connector S.boundaryBasedLoop

open Classical in
@[expose] noncomputable def loopConjugacyClass (S : NormalSystem E) :
    ConjClasses (FundamentalGroup S.boundaryNeighborhoodSpace S.basepoint) :=
  normalSystemLoopConjugacyClass S.basepoint S.boundaryLoop S.connector

@[expose] def loopClassMeetsNormal (S : NormalSystem E) : Prop :=
  conjugacyClassMeets S.loopConjugacyClass S.normalSubgroup

@[expose] def IsNonsingular (S : NormalSystem E) : Prop :=
  InjOn S.singularMap S.sourceComplex.space

open Classical in
@[expose] noncomputable def complexity (S : NormalSystem E) : ℕ := by
  let _ : Finite S.sourceComplex.faces := S.finite_source.to_subtype
  exact simplicialComplexity S.sourceComplex S.vertexMap

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
