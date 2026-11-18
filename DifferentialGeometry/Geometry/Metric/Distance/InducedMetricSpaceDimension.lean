module

public import DifferentialGeometry.Geometry.Metric.Approximation.HausdorffDimensionBound
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem dimH_le_finrank_inducedMetricSpace (g : SmoothRiemannianMetric I M) (s : Set M) :
    letI := inducedMetricSpace g
    dimH s ≤ Module.finrank ℝ E := by
  let := inducedMetricSpace g
  exact (dimH_mono (subset_univ s)).trans
    (DifferentialGeometry.MetricGeometry.dimH_univ_le_finrank_of_riemannian_distance g
      (inducedMetricSpace_hmetric g))

end DifferentialGeometry

end
