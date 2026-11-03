/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaThree

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem DoubleCoverDiagram.exists_isPLHomeomorphOn_image_of_complexity_eq
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (heq : T.complexity = S.complexity) :
    ∃ s : E → F, IsPLHomeomorphOn s S.imageComplex.space T.imageComplex.space ∧
      (∀ x ∈ S.imageComplex.space, R.projection (s x) = x) ∧
      EqOn (s ∘ S.singularMap) T.singularMap S.sourceComplex.space := by
  let _ : Finite S.sourceComplex.faces := S.finite_source.to_subtype
  let _ : Finite T.sourceComplex.faces := T.finite_source.to_subtype
  let _ : Finite S.imageComplex.faces :=
    (S.finite_ambient.subset S.image_faces_subset_ambient).to_subtype
  have hV : ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      [Finite K.faces],
      simplicialComplexVertices K = (SimplicialComplex.finite_vertices K).toFinset := by
    intro K _
    ext v
    simp [simplicialComplexVertices]
  have hc : SimplicialComplex.collisionComplexity S.sourceComplex T.vertexMap =
      SimplicialComplex.collisionComplexity S.sourceComplex S.vertexMap := by
    have hT : T.complexity =
        SimplicialComplex.collisionComplexity T.sourceComplex T.vertexMap := by
      simp [NormalSystem.complexity, simplicialComplexity, vertexCollisionPairs,
        SimplicialComplex.collisionComplexity, SimplicialComplex.collisionPairs, hV]
    have hS : S.complexity =
        SimplicialComplex.collisionComplexity S.sourceComplex S.vertexMap := by
      simp [NormalSystem.complexity, simplicialComplexity, vertexCollisionPairs,
        SimplicialComplex.collisionComplexity, SimplicialComplex.collisionPairs, hV]
    have hTS : SimplicialComplex.collisionComplexity T.sourceComplex T.vertexMap =
        SimplicialComplex.collisionComplexity S.sourceComplex S.vertexMap := by
      rw [← hT, ← hS]
      exact heq
    simpa only [R.sourceComplex_eq] using hTS
  have hMspace : T.imageComplex.space =
      simplicialMap S.sourceComplex T.vertexMap '' S.sourceComplex.space := by
    rw [← R.sourceComplex_eq]
    exact T.image_space
  have hcomp : Set.EqOn (R.projection ∘ simplicialMap S.sourceComplex T.vertexMap)
      (simplicialMap S.sourceComplex S.vertexMap) S.sourceComplex.space := by
    simpa only [NormalSystem.singularMap, R.sourceComplex_eq] using R.source_lift
  obtain ⟨s, hs, hsection, hlift⟩ :=
    SimplicialComplex.exists_isPLHomeomorphOn_image_of_collisionComplexity_eq S.sourceComplex
      S.imageComplex T.imageComplex S.vertexMap T.vertexMap R.projection
      S.source_faces_map S.image_space hMspace hcomp hc
  refine ⟨s, hs, hsection, ?_⟩
  simpa only [NormalSystem.singularMap, R.sourceComplex_eq] using hlift

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem
