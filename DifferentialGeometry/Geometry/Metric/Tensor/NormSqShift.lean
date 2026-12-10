module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Tensor

open scoped Manifold ContDiff

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem normSq0S_add_sub_smul_metricTensor0S
    (g : SmoothRiemannianMetric I M) {x : M}
    (A B : TensorField.Tensor0SSpace 2 I x) {a r l : ℝ}
    (hA : metricTracePair0SAt g A = r)
    (hB : metricTracePair0SAt g B = l) :
    TensorInner.FiberMetric.normSq0S g x 2 (A + B - a • metricTensor0S g x) =
      TensorInner.FiberMetric.normSq0S g x 2 A + TensorInner.FiberMetric.normSq0S g x 2 B + 2 * inner02 g x A B -
        2 * a * (r + l) + a ^ 2 * (Module.finrank ℝ E : ℝ) := by
  rw [TensorInner.Tensor0S.Algebra.normSq0S_sub_smul_metricTensor0S]
  rw [TensorInner.FiberMetric.normSq0S_add]
  rw [metricTracePair0SAt_add, hA, hB]
  change TensorInner.FiberMetric.normSq0S g x 2 A + 2 * TensorInner.FiberMetric.inner0S g x 2 A B + TensorInner.FiberMetric.normSq0S g x 2 B -
      2 * a * (r + l) + a ^ 2 * (Module.finrank ℝ E : ℝ) =
    TensorInner.FiberMetric.normSq0S g x 2 A + TensorInner.FiberMetric.normSq0S g x 2 B + 2 * TensorInner.FiberMetric.inner0S g x 2 A B -
      2 * a * (r + l) + a ^ 2 * (Module.finrank ℝ E : ℝ)
  ring

end DifferentialGeometry.Geometry.Metric.Tensor
