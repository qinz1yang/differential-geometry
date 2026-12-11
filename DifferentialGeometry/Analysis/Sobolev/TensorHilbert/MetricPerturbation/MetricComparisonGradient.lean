module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricComparisonEndomorphism_gradFun
    (q h : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    metricComparisonEndomorphism (I := I) q h x (DifferentialGeometry.Geometry.Operator.gradFun (I := I) q f x) =
      DifferentialGeometry.Geometry.Operator.gradFun (I := I) h f x := by
  apply gradFun_unique h f
  intro v
  rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_inner,
    cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  exact DifferentialGeometry.Geometry.Operator.inner_gradFun q f x v

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation
