module

public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

section Consequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem inducedMetricSpace_properSpace_of_riemannianMetricComplete [T3Space M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete (I := I) g) :
    letI := inducedMetricSpace g
    ProperSpace M := by
  let := inducedMetricSpace g
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun p r hr => ?_
  rw [inducedMetricSpace_closedBall g p hr]
  exact hg.closedEBall_isCompact p r
end Consequences

end DifferentialGeometry
