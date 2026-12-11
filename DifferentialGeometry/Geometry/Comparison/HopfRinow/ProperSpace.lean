module

public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem properSpace_of_riemannianEDistOf_eq {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b)) :
    ProperSpace M := by
  have hg : RiemannianMetricComplete (I := I) g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun p r hr => ?_
  have heq : Metric.closedBall p r = riemannianClosedBallOf g p r := by
    ext y
    rw [Metric.mem_closedBall, dist_comm]
    change dist p y ≤ r ↔ riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal r
    rw [hmetric, ENNReal.ofReal_le_ofReal_iff hr]
  rw [heq]
  exact hg.closedEBall_isCompact p r

end DifferentialGeometry
