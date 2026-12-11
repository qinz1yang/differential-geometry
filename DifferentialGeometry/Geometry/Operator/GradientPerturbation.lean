module

public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Operator.MetricComparison

public section

set_option autoImplicit false
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Analysis.InnerProductSpace
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem abs_inner_gradFun_sub_le_of_metricDerivNorm
    (g h : SmoothRiemannianMetric I M) (F : M → ℝ) (x : M)
    (δ : ℝ) (hδ : δ < 1) (hmetric : metricDerivNorm 0 h g g x ≤ δ) :
    |h.inner x (gradFun h F x) (gradFun h F x) -
      g.inner x (gradFun g F x) (gradFun g F x)| ≤
      δ / (1 - δ) * g.inner x (gradFun g F x) (gradFun g F x) := by
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hmetric
  have hb (v : TangentSpace I x) :
      |h.inner x v v - g.inner x v v| ≤ δ * g.inner x v v := by
    have hm := metricDifference_abs_le h g g x v v
    rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg g x v)] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hmetric (metric_inner_self_nonneg g x v))
  have hgh (v : TangentSpace I x) :
      (1 - δ) * g.inner x v v ≤ h.inner x v v ∧
        h.inner x v v ≤ (1 + δ) * g.inner x v v := by
    have h := abs_le.mp (hb v)
    constructor <;> nlinarith
  have h := abs_dualNormSq_sub_le (DifferentialGeometry.Geometry.Metric.metricFlatLinear g x) (DifferentialGeometry.Geometry.Metric.metricFlatLinear h x)
    (fun v w => g.symm x v w) (fun v w => h.symm x v w)
    (fun v hv => by simpa only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply] using g.pos x v hv)
    (fun v hv => by simpa only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply] using h.pos x v hv)
    hδ0 hδ (by
      intro v
      simpa only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply] using hgh v)
    (mfderiv I 𝓘(ℝ, ℝ) F x).toLinearMap
  simpa only [dualNormSq_metricFlatLinear_gradFun] using h

end DifferentialGeometry.Geometry.Operator
