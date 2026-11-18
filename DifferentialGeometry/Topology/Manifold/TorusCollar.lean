module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem range_halfCollarModel :
    range (torusModel.prod (𝓡∂ 1)) =
      {v | 0 ≤ ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) v} := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  ext v
  simp [torusModel]

theorem halfCollar_isBoundaryPoint_halfZero (t : Torus) :
    halfCollarModel.IsBoundaryPoint (t, halfZero) := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  intro h
  change (t, halfZero) ∈ halfCollarModel.interior (Torus × EuclideanHalfSpace 1) at h
  rw [ModelWithCorners.interior_prod] at h
  have hh := h.2
  change (modelWithCornersEuclideanHalfSpace 1).IsInteriorPoint halfZero at hh
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at hh
  change (0 : ℝ) < 0 at hh
  exact lt_irrefl _ hh


theorem finrank_halfCollarTangent (q : Torus × EuclideanHalfSpace 1) :
    Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace halfCollarModel q) := by
  change 3 = Module.finrank ℝ
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
  rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin]

end DifferentialGeometry.Topology.Manifold
