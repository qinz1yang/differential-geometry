module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field

public section

noncomputable section
open Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

theorem tensor02CovDeriv_add
    (A B : Tensor0SField (I := J) (M := N) (n := ∞) 2)
    (gRef : SmoothRiemannianMetric J N) (a : ℕ) :
    tensor02CovDeriv (I := J) (A + B) gRef a =
      tensor02CovDeriv (I := J) A gRef a + tensor02CovDeriv (I := J) B gRef a := by
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_add]

theorem tensor02CovDerivNorm_add_le (a : ℕ)
    (A B : Tensor0SField (I := J) (M := N) (n := ∞) 2)
    (cov nrm : SmoothRiemannianMetric J N) (y : N) :
    tensor02CovDerivNormWith (I := J) a (A + B) cov nrm y ≤
      tensor02CovDerivNormWith (I := J) a A cov nrm y +
        tensor02CovDerivNormWith (I := J) a B cov nrm y := by
  unfold tensor02CovDerivNormWith
  rw [tensor02CovDeriv_add (J := J) A B cov a]
  exact _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le (I := J) nrm y (a + 2)
    (tensor02CovDeriv (I := J) A cov a y) (tensor02CovDeriv (I := J) B cov a y)

end DifferentialGeometry.Geometry.Connection
