/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryOpenCollar
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryChart

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_boundary_chart_glued₂_space_in_double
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
        ∀ z ∈ e.source, z ∈ frontier C ↔ ℓ (e z) = 0 := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (double 3 K).space :=
    combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι : E → E × E × ℝ := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C : Set (double 3 K).space :=
    ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  change ∀ y ∈ frontier C, _
  intro y hy
  obtain ⟨T, W, B, ε, hε, hε1, -, hT, hB, hopen, hcenter, hzero⟩ :=
    exists_open_bicollar_glued₂_space_in_double K hK p univ Filter.univ_mem
  exact exists_boundary_chart_of_open_product_piece (S := frontier C) (W := W)
    T B hT hε hε1 hB hopen hcenter hzero hy

end DifferentialGeometry.Topology.PiecewiseLinear
