import Mathlib.Geometry.Manifold.BumpFunction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.BumpFunction

noncomputable section
open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

end DifferentialGeometry.Topology.Manifold
