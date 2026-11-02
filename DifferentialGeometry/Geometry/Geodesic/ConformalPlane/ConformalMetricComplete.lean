import DifferentialGeometry.Geometry.Connection.ConformalEuclidean
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Euclidean

set_option autoImplicit false

noncomputable section

open Set Metric Bundle Manifold
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianMetricComplete_conformal {ρt : ℂ → ℝ} (hρt : ∀ z, 0 < ρt z)
    (hf : ContDiff ℝ ∞ (fun z => Real.log (ρt z))) {δ : ℝ} (hδ : 0 < δ)
    (hδρ : ∀ z, δ ≤ ρt z) :
    RiemannianMetricComplete (I := 𝓘(ℝ, ℂ))
      (conformalEuclideanMetric (fun z => Real.log (ρt z)) hf) := by
  have hE : RiemannianMetricComplete (I := 𝓘(ℝ, ℂ)) (standardEuclideanMetric ℂ) := by
    rw [show standardEuclideanMetric ℂ = euclideanMetric ℂ from rfl]
    exact euclideanMetric_complete (E := ℂ)
  have hl : ∀ (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z),
      δ ^ 2 * (standardEuclideanMetric ℂ).inner z v v ≤
        (conformalEuclideanMetric (fun z => Real.log (ρt z)) hf).inner z v v := by
    intro z v
    change δ ^ 2 * inner ℝ (v : ℂ) v ≤ Real.exp (2 * Real.log (ρt z)) * inner ℝ (v : ℂ) v
    have h2 : Real.exp (2 * Real.log (ρt z)) = ρt z ^ 2 := by
      rw [show 2 * Real.log (ρt z) = Real.log (ρt z) + Real.log (ρt z) by ring,
        Real.exp_add, Real.exp_log (hρt z)]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (hδρ z) 2)
      real_inner_self_nonneg
  exact RiemannianMetricComplete.of_lower hE (c := δ ^ 2) (by positivity) hl

end DifferentialGeometry.Geometry
