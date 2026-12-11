module

public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

@[expose] public section

open scoped Manifold

namespace DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary





instance instNonemptyBoundaryHThree : Nonempty (HasSmoothBoundary.boundaryH (𝓡∂ 3)) :=
  show Nonempty (EuclideanSpace ℝ (Fin 2)) from inferInstance





end DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary
