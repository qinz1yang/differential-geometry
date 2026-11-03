/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryChart
public import DifferentialGeometry.Topology.PiecewiseLinear.HalfSpaceChart

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_halfSpace_chart_glued₂_space_in_double
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (p : K.space) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    ∀ y ∈ frontier C,
      ∃ (e : OpenPartialHomeomorph (double 3 K).space (EuclideanSpace ℝ (Fin 3)))
        (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
        e ∈ (plGroupoid 3).maximalAtlas (double 3 K).space ∧ ℓ ≠ 0 ∧ y ∈ e.source ∧
        (∀ z ∈ e.source, z ∈ C ↔ 0 ≤ ℓ (e z)) ∧
        ∀ z ∈ e.source, z ∈ frontier C ↔ ℓ (e z) = 0 := by
  classical
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  change ∀ y ∈ frontier C, _
  intro y hy
  obtain ⟨hC, -⟩ := exists_bicollar_glued₂_space_in_double K hK p
  obtain ⟨e, ℓ, he, hℓ, hye, hBd⟩ := exists_boundary_chart_glued₂_space_in_double K hK p y hy
  exact exists_halfSpace_chart_of_frontier_chart hC.closure_interior hy e he hye ℓ hℓ hBd


end DifferentialGeometry.Topology.PiecewiseLinear
