import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ENNReal Topology Manifold ContDiff

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Geometry.Riemannian

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem normalized_volume_and_derivatives {X : Type*} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [SigmaCompactSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hball : ∀ q : X, ∀ s : ℝ, riemannianBallOf g q s = ball q s)
    {p : X} {v b : ℝ} {K : ℕ} (Acurv : ℝ → ℝ)
    (hvol0 : v ≤ (riemannianVolumeMeasure 𝓘(ℝ, E3) X g
      (riemannianBallOf g p 1)).toReal)
    (hder0 : ∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf g p R, curvatureDerivativeNorm g k y ≤ Acurv R) :
    ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) X g (ball p 1) ∧
      ∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R,
        curvDerivNorm k g y ≤ Acurv R := by
  refine ⟨?_, ?_⟩
  · rw [← hball p 1]
    exact (ENNReal.ofReal_le_ofReal hvol0).trans ENNReal.ofReal_toReal_le
  · intro R hR hRb k hk y hy
    rw [← hball p R] at hy
    have hd := hder0 R hR hRb k hk y hy
    rwa [curvatureDerivativeNorm_eq_curvDerivNorm] at hd

end DifferentialGeometry.Geometry.Riemannian
