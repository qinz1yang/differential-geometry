import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.SharpPerturbation

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Metric

theorem metricSharp_difference_bound_of_covector_difference
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g gRef : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x →ₗ[ℝ] ℝ) (δ η : ℝ) (hδ : δ < 1) (hη : 0 ≤ η)
    (hmetric : metricDerivNorm (I := I) 0 g gRef gRef x ≤ δ)
    (hcovector : ∀ v : TangentSpace I x,
      |α v - β v| ≤ η * Real.sqrt (gRef.inner x v v)) :
    let b := metricSharp gRef x β
    let d := metricSharp g x α - b
    Real.sqrt (gRef.inner x d d) ≤
      (η + δ * Real.sqrt (gRef.inner x b b)) / (1 - δ) := by
  dsimp only
  have hbound (v w : TangentSpace I x) :
      |g.inner x v w - gRef.inner x v w| ≤
        δ * Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by
    apply (metricDifference_abs_le g gRef gRef x v w).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmetric (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact norm_sharp_sub_sharp_le (g.inner x) (gRef.inner x)
    (fun v hv => gRef.pos x v hv)
    (metricSharp g x) (metricSharp gRef x)
    (fun a v => inner_metricSharp g x a v)
    (fun b v => inner_metricSharp gRef x b v)
    α β hδ hη hbound hcovector

end DifferentialGeometry.Geometry.Metric
