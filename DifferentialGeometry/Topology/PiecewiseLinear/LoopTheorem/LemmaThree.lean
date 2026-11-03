/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.SimplicialComplex.VertexCollision

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

namespace NormalSystem

open Classical in
theorem vertexCollisionPairs_subset_of_factorization
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (f : E → F) (g : E → G) (p : G → F)
    (factorization : ∀ v ∈ K.vertices, p (g v) = f v) :
    vertexCollisionPairs K g ⊆ vertexCollisionPairs K f := by
  exact SimplicialComplex.collisionPairs_subset_of_factorsThrough (simplicialComplexVertices K) f g p
    (fun v hv => factorization v ((mem_simplicialComplexVertices K).mp hv))

open Classical in
theorem simplicialComplexity_le_of_factorization
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (f : E → F) (g : E → G) (p : G → F)
    (factorization : ∀ v ∈ K.vertices, p (g v) = f v) :
    simplicialComplexity K g ≤ simplicialComplexity K f := by
  simpa [simplicialComplexity, vertexCollisionPairs, SimplicialComplex.collisionPairs] using
    (SimplicialComplex.collisionPairs_card_le_of_factorsThrough (simplicialComplexVertices K) f g p
      (fun v hv => factorization v ((mem_simplicialComplexVertices K).mp hv))).2

open Classical in
theorem simplicialComplexity_lt_of_factorization_of_separated
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (f : E → F) (g : E → G) (p : G → F)
    (factorization : ∀ v ∈ K.vertices, p (g v) = f v)
    (separated :
      ∃ v ∈ K.vertices, ∃ w ∈ K.vertices,
        v ≠ w ∧ f v = f w ∧ g v ≠ g w) :
    simplicialComplexity K g < simplicialComplexity K f := by
  simpa [simplicialComplexity, vertexCollisionPairs, SimplicialComplex.collisionPairs] using
    SimplicialComplex.collisionPairs_card_lt_of_factorsThrough_of_separated (simplicialComplexVertices K) f g p
      (fun v hv => factorization v ((mem_simplicialComplexVertices K).mp hv))
      (by obtain ⟨v, hv, w, hw, hvw, hfvw, hgvw⟩ := separated
          exact ⟨v, (mem_simplicialComplexVertices K).mpr hv, w,
            (mem_simplicialComplexVertices K).mpr hw, hvw, hfvw, hgvw⟩)

open Classical in
theorem eq_vertexMap_of_eq_simplicialComplexity_of_factorization
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (f : E → F) (g : E → G) (p : G → F)
    (factorization : ∀ v ∈ K.vertices, p (g v) = f v)
    (complexity_eq : simplicialComplexity K g = simplicialComplexity K f)
    {v w : E} (hv : v ∈ K.vertices) (hw : w ∈ K.vertices)
    (hfvw : f v = f w) : g v = g w := by
  exact SimplicialComplex.eq_of_collisionPairs_card_eq_of_factorsThrough (simplicialComplexVertices K) f g p
    (fun u hu => factorization u ((mem_simplicialComplexVertices K).mp hu))
    (by simpa [simplicialComplexity, vertexCollisionPairs, SimplicialComplex.collisionPairs] using complexity_eq)
    ((mem_simplicialComplexVertices K).mpr hv) ((mem_simplicialComplexVertices K).mpr hw) hfvw

open Classical in
theorem injOn_vertexMap_iff_of_eq_simplicialComplexity_of_factorization
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (f : E → F) (g : E → G) (p : G → F)
    (factorization : ∀ v ∈ K.vertices, p (g v) = f v)
    (complexity_eq : simplicialComplexity K g = simplicialComplexity K f) :
    InjOn f K.vertices ↔ InjOn g K.vertices := by
  have hV : (simplicialComplexVertices K : Set E) = K.vertices := by
    ext v
    simp
  rw [← hV]
  exact SimplicialComplex.injOn_iff_of_collisionPairs_card_eq_of_factorsThrough (simplicialComplexVertices K) f g p
    (fun v hv => factorization v ((mem_simplicialComplexVertices K).mp hv))
    (by simpa [simplicialComplexity, vertexCollisionPairs, SimplicialComplex.collisionPairs] using complexity_eq)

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

open Classical in
theorem exists_nonsingular_cell_of_stallings_induction
    (lemmaOne :
      ∀ {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N))),
        IsPLSphere 2 S.boundaryComponent → Nonempty (NonsingularCell S))
    (lemmaTwo :
      ∀ {N N' : ℕ} {S : NormalSystem (EuclideanSpace ℝ (Fin N))}
        {T : NormalSystem (EuclideanSpace ℝ (Fin N'))},
        DoubleCoverReduction S T → Nonempty (NonsingularCell T) →
          Nonempty (NonsingularCell S))
    (nonorientableDoubleCover :
      ∀ {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N))),
        ¬S.IsOrientableManifold →
          ∃ (N' : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N'))),
            Nonempty (DoubleCoverReduction S T))
    (orientableNonsphericalBoundaryDoubleCover :
      ∀ {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N))),
        S.IsOrientableManifold → ¬IsPLSphere 2 S.boundaryComponent →
          ∃ (N' : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N'))),
            Nonempty (DoubleCoverReduction S T))
    {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N))) :
    Nonempty (NonsingularCell S) := by
  have inductionStatement :
      ∀ k : ℕ, ∀ (N : ℕ) (S : NormalSystem (EuclideanSpace ℝ (Fin N))),
        S.complexity = k → Nonempty (NonsingularCell S) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k inductionHypothesis =>
        intro N S hcomplexity
        by_cases sphereBoundary : IsPLSphere 2 S.boundaryComponent
        · exact lemmaOne S sphereBoundary
        · by_cases orientable : S.IsOrientableManifold
          · obtain ⟨N', T, ⟨reduction⟩⟩ :=
              orientableNonsphericalBoundaryDoubleCover S orientable sphereBoundary
            apply lemmaTwo reduction
            apply inductionHypothesis T.complexity
            · simpa only [hcomplexity] using reduction.complexity_lt
            · rfl
          · obtain ⟨N', T, ⟨reduction⟩⟩ := nonorientableDoubleCover S orientable
            apply lemmaTwo reduction
            apply inductionHypothesis T.complexity
            · simpa only [hcomplexity] using reduction.complexity_lt
            · rfl
  exact inductionStatement S.complexity N S rfl

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
