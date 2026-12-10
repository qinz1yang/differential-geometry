module

public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.RiemannianShortCurves
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Topology.MetricSpace.CurveMidpoint
public import DifferentialGeometry.Topology.MetricSpace.GeodesicMidpoint

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.HopfRinow

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem segments_of_riemannianEDistOf_eq {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b)) :
    ∀ x y : M, ∃ f : Icc (0 : ℝ) 1 → M,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
        ∀ s t, dist (f s) (f t) = dist x y * dist s t := by
  have hg : RiemannianMetricComplete (I := I) g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  have : ProperSpace M := by
    refine ProperSpace.of_isCompact_closedBall_of_le 0 fun p r hr => ?_
    have heq : Metric.closedBall p r = riemannianClosedBallOf g p r := by
      ext y
      rw [Metric.mem_closedBall, dist_comm]
      change dist p y ≤ r ↔ riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal r
      rw [hmetric, ENNReal.ofReal_le_ofReal_iff hr]
    rw [heq]
    exact hg.closedEBall_isCompact p r
  intro x y
  exact Metric.exists_metric_segment_of_approximate_midpoints
    (Metric.approximate_midpoints_of_arbitrarily_short_curves
      (fun a b η hη => DifferentialGeometry.Geometry.Metric.exists_arbitrarily_short_riemannian_curve
        g hmetric a b hη)) x y

end DifferentialGeometry.Geometry.Comparison.HopfRinow
