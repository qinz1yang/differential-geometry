import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Metric.LengthPerturbation
import DifferentialGeometry.Analysis.InnerProductSpace.NormalizationStability

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Metric

theorem normalized_axis_for_perturbed_metric
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g gRef : SmoothRiemannianMetric I M) (x : M) (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (hmetric : metricDerivNorm 0 g gRef gRef x ≤ δ)
    (v : TangentSpace I x) (hv : gRef.inner x v v = 1) :
    let e := (Real.sqrt (g.inner x v v))⁻¹ • v
    g.inner x e e = 1 ∧
      (∀ z : TangentSpace I x,
        (g.inner x e z) • e = (g.inner x v z / g.inner x v v) • v) ∧
      Real.sqrt (gRef.inner x (e - v) (e - v)) ≤ 2 * δ := by
  let h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    g.inner x - gRef.inner x
  have htie : ∀ v w : TangentSpace I x,
      g.inner x v w = gRef.inner x v w + h v w := by
    intro v w
    simp [h]
  have hbound : ∀ v w : TangentSpace I x,
      |h v w| ≤ δ * Real.sqrt (gRef.inner x v v) *
        Real.sqrt (gRef.inner x w w) := by
    intro v w
    have hdiff := metricDifference_abs_le g gRef gRef x v w
    change |g.inner x v w - gRef.inner x v w| ≤
      metricDerivNorm 0 g gRef gRef x * Real.sqrt (gRef.inner x v v) *
        Real.sqrt (gRef.inner x w w) at hdiff
    have hv0 : 0 ≤ Real.sqrt (gRef.inner x v v) := Real.sqrt_nonneg _
    have hw0 : 0 ≤ Real.sqrt (gRef.inner x w w) := Real.sqrt_nonneg _
    have hstep : metricDerivNorm 0 g gRef gRef x * Real.sqrt (gRef.inner x v v) ≤
        δ * Real.sqrt (gRef.inner x v v) :=
      mul_le_mul_of_nonneg_right hmetric hv0
    exact hdiff.trans (mul_le_mul_of_nonneg_right hstep hw0)
  simpa only [h] using
    DifferentialGeometry.Analysis.InnerProductSpace.normalization_stability_of_inner_perturbation
      (g.inner x) (gRef.inner x) h htie hδ hbound v hv

end DifferentialGeometry.Geometry.Metric
