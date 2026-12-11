module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem normSq0S_sub_smul_metricTensor0S
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : TensorField.Tensor0SSpace 2 I x) (a : ℝ) :
    FiberMetric.normSq0S g x 2 (A - a • metricTensor0S g x) =
      FiberMetric.normSq0S g x 2 A - 2 * a * metricTracePair0SAt g A +
        a ^ 2 * (Module.finrank ℝ E : ℝ) := by
  obtain ⟨basis, hON⟩ := Coordinates.exists_orthonormal_basis g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis g x basis
      (Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := Coordinates.metricInverseInBasis_of_orthonormal g basis hON
    intro i j
    simpa [Coordinates.identityInvMetric, Coordinates.diagonalInvMetric] using h i j
  have hmetric : FiberMetric.normSq0S g x 2 (metricTensor0S g x) =
      (Module.finrank ℝ E : ℝ) := by
    change FiberMetric.normSq0S g x 2 (metricTensor0S g x) =
      (Module.finrank ℝ (TangentSpace I x) : ℝ)
    simpa only [Fintype.card_fin] using
      normSq0S_metricTensor0S_eq_card g basis
        (Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) hinv
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_sub,
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right,
    FiberMetric.normSq0S_eq_inner (A := a • metricTensor0S g x),
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left,
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right, ← FiberMetric.normSq0S_eq_inner, hmetric]
  rw [FiberMetric.inner0S_symm g x A (metricTensor0S g x)]
  change _ = _
  dsimp only [metricTracePair0SAt]
  ring

end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
