import DifferentialGeometry.Geometry.Measure.Area.FlowFrameDensity
import DifferentialGeometry.Geometry.Measure.Area.GramFirstDerivative
import DifferentialGeometry.Geometry.MinimalSurface.Curvature.DiskTensionTrace
import DifferentialGeometry.Geometry.Submanifold.Variation.NormalMetricDerivative

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped ContDiff Manifold Topology BigOperators

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

end DifferentialGeometry.Geometry
