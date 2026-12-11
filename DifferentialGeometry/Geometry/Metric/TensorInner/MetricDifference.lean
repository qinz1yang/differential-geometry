module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Restriction

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
theorem metricDerivNorm_eq_tensor02CovDerivNormWith_of_eqOn
    (U : TopologicalSpace.Opens N)
    (G : SmoothRiemannianMetric J U)
    (h : SmoothRiemannianMetric J N)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := J) (M := N)
      (n := ∞) 2)
    (hT : ∀ (z : U) (slots : Fin 2 → TangentSpace J z),
      (metricTensorField G - metricTensorField (h.restrictOpen U)) z slots =
        T (z : N) slots)
    (a : ℕ) (y : U) :
    Convergence.metricDerivNorm (I := J) a G (h.restrictOpen U) (h.restrictOpen U) y =
      Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := J) a T h h (y : N) := by
  let hR := h.restrictOpen U
  have htower := Convergence.CovariantDerivative.covDerivOfField_restrictOpen (I := J) h U
    (metricTensorField G - metricTensorField hR) T hT a y
  have hdiff : Convergence.metricDiffCovDerivAt (I := J) a G hR hR y =
      Convergence.CovariantDerivative.covDerivOfField (I := J) h T a (y : N) := by
    have hsub : Convergence.metricDiffCovDerivAt (I := J) a G hR hR y =
        Convergence.CovariantDerivative.covDerivOfField (I := J) hR
          (metricTensorField G - metricTensorField hR) a y := by
      rw [Convergence.CovariantDerivative.covDerivOfField_sub]
      rfl
    rw [hsub]
    exact ContinuousMultilinearMap.ext htower
  change Real.sqrt (FiberMetric.normSq0S (I := J) hR y (a + 2)
    (Convergence.metricDiffCovDerivAt (I := J) a G hR hR y)) = _
  rw [hdiff]
  unfold Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith
  rw [Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field]
  congr 1
  exact Tensor0S.normSq0S_restrictOpen_apply (I := J) h U (a + 2) y _

end DifferentialGeometry.Geometry.Metric.TensorInner
