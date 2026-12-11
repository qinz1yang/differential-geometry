module

public import DifferentialGeometry.Analysis.FiniteDimensional.CompleteSpace
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

theorem iteratedMetricCovariantDerivative_eq_iterCov
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) s) (k : ℕ) (x : M) :
    iteratedMetricCovariantDerivative g s (fun y => A y) k x =
      iterCov g s A k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change metricCovariantDerivative g (s + k)
      (iteratedMetricCovariantDerivative g s (fun y => A y) k) x = _
    have heq : iteratedMetricCovariantDerivative g s (fun y => A y) k =
        fun y => iterCov g s A k y := by
      funext y
      exact ih y
    rw [heq]
    rfl

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem metricDerivNorm_eq_iteratedMetricCovariantDerivative
    (g h G : SmoothRiemannianMetric I M) (k : ℕ) (x : M) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm k g h G x =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm G x (2 + k)
        (iteratedMetricCovariantDerivative G 2
          (fun y => metricTensorField g y - metricTensorField h y) k x) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis G x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis G x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal G basis hON
    intro i j
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' i j
  rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_eq_iterCov g h G k basis hinv]
  change _ = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm G x (2 + k)
    (iteratedMetricCovariantDerivative G 2
      (fun y => (metricTensorField g - metricTensorField h) y) k x)
  rw [iteratedMetricCovariantDerivative_eq_iterCov]
  rfl

theorem metricDerivNorm_eq_iterated_inner_difference
    (g h G : SmoothRiemannianMetric I M) (k : ℕ) (x : M) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm k g h G x =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm G x (2 + k)
        (iteratedMetricCovariantDerivative G 2
          (fun y => ((continuousMultilinearCurryFin1 ℝ (TangentSpace I y) ℝ).symm.toContinuousLinearMap.comp
            (g.inner y - h.inner y)).uncurryLeft) k x) := by
  have herror :
      (fun y => ((continuousMultilinearCurryFin1 ℝ (TangentSpace I y) ℝ).symm.toContinuousLinearMap.comp
        (g.inner y - h.inner y)).uncurryLeft) =
        (fun y => metricTensorField g y - metricTensorField h y) := by
    funext y
    ext v
    change g.inner y (v 0) (v 1) - h.inner y (v 0) (v 1) =
      metricTensorField g y v - metricTensorField h y v
    rw [metricTensorField_apply, metricTensorField_apply]
  rw [herror]
  exact metricDerivNorm_eq_iteratedMetricCovariantDerivative g h G k x

end DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
