module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothDirections

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem inwardMinimizingDirections_eq_finiteMinimizingDirectionsTo
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (n q : M) :
    DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections g hEnorm n q =
      finiteMinimizingDirectionsTo g {n} q := by
  ext v
  rw [mem_inwardMinimizingDirections_iff_expMap]
  change _ ↔ (g.inner q v v = 1 ∧
    g.expMap (⟨q, Metric.infDist q {n} • v⟩ : TangentBundle I M) ∈ ({n} : Set M))
  rw [Metric.infDist_singleton, mem_singleton_iff, dist_comm]

end Bundle.ContMDiffRiemannianMetric
