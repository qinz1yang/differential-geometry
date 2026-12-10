module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

open DifferentialGeometry.Geometry.Metric.Convergence

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metric_error_norm_le_of_quadratic_control
    (g h : SmoothRiemannianMetric I M) (x : M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hquad : ∀ v : TangentSpace I x,
      |g.inner x v v - h.inner x v v| ≤ δ * h.inner x v v) :
    tensor02CovDerivNormWith (I := I) 0 (metricTensorField g - metricTensorField h) h h x ≤
      4 * (Module.finrank ℝ (TangentSpace I x) : ℝ) * δ := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) h x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) h x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have hi := TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) h basis hON
    intro i j
    simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using hi i j
  let T : TensorField.Tensor0SSpace 2 I x := metricTensorField g x - metricTensorField h x
  have hcomp (slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) :
      |TensorField.Coordinates.component0S (I := I) basis T slots| ≤ 4 * δ := by
    have h := metricDifference_comp_le g h (C := δ + 1) (by linarith) x basis hON
      (fun v => by simpa only [add_sub_cancel_right] using hquad v) (slots 0) (slots 1)
    simpa only [T, TensorField.Coordinates.component0S_apply, TensorField.Tensor0SSpace.sub_apply, metricTensorField_apply,
      add_sub_cancel_right] using h
  have hbound := TensorInner.Tensor0S.Coordinates.normSq0S_le_card_of_component_bound (I := I) h x 2 basis hinv T
    (4 * δ) (by positivity) hcomp
  have hcard : (Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 := by simp
  rw [hcard] at hbound
  change Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 2 T) ≤ _
  calc
    Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 2 T) ≤
        Real.sqrt ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 * (4 * δ) ^ 2) :=
      Real.sqrt_le_sqrt hbound
    _ = 4 * (Module.finrank ℝ (TangentSpace I x) : ℝ) * δ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ 4 * δ)]
      ring

end DifferentialGeometry.Geometry.Metric
