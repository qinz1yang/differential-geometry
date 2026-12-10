module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem metricCovDeriv_metric_eq_zero (g : SmoothRiemannianMetric I N) (a : ℕ) :
    metricCovDeriv (I := I) g g (a + 1) = 0 := by
  rw [metricCovDeriv_eq_covDerivOfField, DerivativeNorm.covDerivOfField_eq_iterCov, iterCov_metric_zero,
    Tensor0SField.domDomCongr_zero]

theorem tensor02CovDeriv_sub_metricTensorField
    (g : SmoothRiemannianMetric I N)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) 2) (a : ℕ) :
    Bounds.tensor02CovDeriv (I := I) (A - Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g) g (a + 1) =
      Bounds.tensor02CovDeriv (I := I) A g (a + 1) := by
  rw [tensor02_cov_deriv_eq_cov_deriv_of_field, tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_sub,
    ← metricCovDeriv_eq_covDerivOfField, metricCovDeriv_metric_eq_zero, sub_zero]


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
