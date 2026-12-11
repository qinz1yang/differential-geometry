/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularNormalForm.Defs

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
structure NormalSingularSetTriangulation
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : SingularTwoCell M) (BdM : Set M) where
  carrier : Set M
  piece : PLPiece 3 M carrier
  complex : Geometry.SimplicialComplex ℝ
    (EuclideanSpace ℝ (Fin piece.ambientDim))
  finite_faces : complex.faces.Finite
  faces_subset : complex.faces ⊆ piece.piece.complex.faces
  isManifoldWithBoundary : IsCombinatorialManifoldWithBoundary 1 complex
  map_space : piece.piece.map '' complex.space = doublePointSet D D.domain
  map_boundary : piece.piece.map '' (boundaryComplex 1 complex).space =
    doublePointSet D D.domain ∩ BdM

open Classical in
structure NormalSingularCellData
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : SingularTwoCell M) (BdM B : Set M) where
  locallyInjective : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, Set.InjOn D U
  fiber_le_two : ∀ y, (D.domain ∩ D ⁻¹' {y}).encard ≤ 2
  boundary_image_subset : Set.range D.boundary ⊆ B
  image_inter_boundary : D '' D.domain ∩ BdM = Set.range D.boundary
  singularSet : NormalSingularSetTriangulation D BdM
  crossing : ∀ y ∈ doublePointSet D D.domain,
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
        (e '' (e.source ∩ BdM)) (e y)

namespace NormalSingularSetTriangulation

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM : Set M}

abbrev Branch (T : NormalSingularSetTriangulation D BdM) :=
  (SimplicialComplex.edgeGraph T.complex).ConnectedComponent

def IsBoundaryBranch (T : NormalSingularSetTriangulation D BdM)
    (c : T.Branch) : Prop :=
  ∃ v, v ∈ c.supp ∧
    ((SimplicialComplex.edgeGraph T.complex).neighborSet v).ncard = 1

open Classical in
noncomputable def closedBranchCount (T : NormalSingularSetTriangulation D BdM) : ℕ :=
  Nat.card {c : T.Branch // ¬T.IsBoundaryBranch c}

open Classical in
noncomputable def boundaryBranchCount (T : NormalSingularSetTriangulation D BdM) : ℕ :=
  Nat.card {c : T.Branch // T.IsBoundaryBranch c}

open Classical in
noncomputable def complexity (T : NormalSingularSetTriangulation D BdM) : ℕ :=
  T.closedBranchCount + T.boundaryBranchCount

end NormalSingularSetTriangulation

end DifferentialGeometry.Topology.PiecewiseLinear
