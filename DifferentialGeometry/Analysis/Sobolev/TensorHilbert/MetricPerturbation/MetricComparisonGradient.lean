import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricComparisonEndomorphism_gradFun
    (q h : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    metricComparisonEndomorphism (I := I) q h x (gradFun (I := I) q f x) =
      gradFun (I := I) h f x := by
  apply gradFun_unique h f
  intro v
  rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_inner,
    cotangentToDualLinear_apply, cotangentToDual_g0FlatCLM]
  exact inner_gradFun q f x v

end DifferentialGeometry.Geometry.Operator
