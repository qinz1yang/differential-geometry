module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

set_option backward.isDefEq.respectTransparency false in
theorem covDerivAlong_euclideanMetric_eq_deriv (γ : ℝ → V)
    (W : ℝ → V) (t : ℝ) :
    CovariantDerivativeAlong.covDerivAlong (euclideanMetric (E := V)) γ W t = deriv W t := by
  have hrep : CovariantDerivativeAlong.chartRepAt (I := 𝓘(ℝ, V)) γ W t = fun s => W s := by
    funext s
    rw [CovariantDerivativeAlong.chartRepAt_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  rw [CovariantDerivativeAlong.covDerivAlong_def, DifferentialGeometry.Geometry.Connection.ParallelTransport.chartCovDerivAlong_def,
    hrep, chartChristoffelContraction_euclideanMetric, add_zero,
    TangentBundle.symmL_model_space]
  rfl

end DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
