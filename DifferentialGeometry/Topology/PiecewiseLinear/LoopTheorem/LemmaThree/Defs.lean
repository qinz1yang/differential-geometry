/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseAffine
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Covering.Basic

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

namespace NormalSystem

open Classical in
noncomputable def boundaryComponent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : NormalSystem E) : Set E :=
  connectedComponentIn S.boundaryComplex.space (S.boundaryLoop 0 : E)

open Classical in
noncomputable def IsOrientableManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : NormalSystem E) : Prop := by
  let _ : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
  exact IsOrientable 3 S.manifoldComplex

open Classical in
structure NonsingularCell
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : NormalSystem E) where
  sourceComplex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))
  finite_source : sourceComplex.faces.Finite
  source_isPLBall : IsPLBall 2 sourceComplex.space
  vertexMap : EuclideanSpace ℝ (Fin 2) → E
  source_faces_map :
    ∀ s ∈ sourceComplex.faces, s.image vertexMap ∈ S.manifoldComplex.faces
  nonsingular : InjOn (simplicialMap sourceComplex vertexMap) sourceComplex.space
  boundaryLoop : freeLoop S.boundaryNeighborhoodSpace
  boundary_range :
    Set.range (fun θ => (boundaryLoop θ : E)) =
      simplicialMap sourceComplex vertexMap '' frontier sourceComplex.space
  connector : Path S.basepoint (boundaryLoop 0)
  loopClass_avoids_normal :
    ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass S.basepoint boundaryLoop connector) S.normalSubgroup

open Classical in
structure DoubleCoverDiagram
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : NormalSystem E) (T : NormalSystem F) where
  projection : F → E
  projection_mapsTo : MapsTo projection T.ambientComplex.space S.manifoldComplex.space
  isCoveringMap : IsCoveringMap
    (projection_mapsTo.restrict projection T.ambientComplex.space S.manifoldComplex.space)
  fiber_card : ∀ x,
    ((projection_mapsTo.restrict projection T.ambientComplex.space S.manifoldComplex.space)
      ⁻¹' {x}).encard = 2
  isPiecewiseAffineOn_projection : IsPiecewiseAffineOn projection T.ambientComplex.space
  sourceComplex_eq : T.sourceComplex = S.sourceComplex
  source_lift : EqOn (projection ∘ T.singularMap) S.singularMap S.sourceComplex.space
  boundaryMap : C(T.boundaryNeighborhoodSpace, S.boundaryNeighborhoodSpace)
  boundaryMap_eq : ∀ x, (boundaryMap x : E) = projection (x : F)
  basepoint_eq : boundaryMap T.basepoint = S.basepoint
  normalSubgroup_eq : T.normalSubgroup =
    S.normalSubgroup.comap (FundamentalGroup.mapOfEq boundaryMap basepoint_eq)

open Classical in
structure DoubleCoverReduction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (S : NormalSystem E)
    (T : NormalSystem (EuclideanSpace ℝ (Fin N))) extends DoubleCoverDiagram S T where
  complexity_lt : T.complexity < S.complexity
end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
