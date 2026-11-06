module

public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

@[expose] public section

open scoped Manifold

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary
namespace HasSmoothBoundary

instance instNonemptyBoundaryHThree : Nonempty (HasSmoothBoundary.boundaryH (𝓡∂ 3)) :=
  show Nonempty (EuclideanSpace ℝ (Fin 2)) from inferInstance

end HasSmoothBoundary
end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
