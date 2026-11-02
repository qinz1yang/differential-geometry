import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonGluing

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {N M : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]

theorem nonempty_metricComparisonOn_congr_reference
    {h h' : ℝ → SmoothRiemannianMetric I3 N}
    {g : ℝ → SmoothRiemannianMetric I3 M} {F : N → M}
    {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps)
    (heq : Set.EqOn h' h times) :
    Nonempty (MetricComparisonOn h' g F U times order eps) := by
  exact DifferentialGeometry.Geometry.Metric.MetricComparisonOn.congr_reference C heq

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
