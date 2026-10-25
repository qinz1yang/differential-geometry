import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Mixed
import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Vertical
import DifferentialGeometry.Geometry.Curvature.Algebraic.SplitPlane
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

end DifferentialGeometry.Geometry.Curvature
