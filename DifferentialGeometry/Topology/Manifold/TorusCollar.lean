module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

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

end DifferentialGeometry.Topology.Manifold
