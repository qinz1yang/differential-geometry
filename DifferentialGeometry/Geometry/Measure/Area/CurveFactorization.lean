import Mathlib.Analysis.Calculus.Rademacher
import DifferentialGeometry.Geometry.Measure.Area.Manifold
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.TracePhaseAnnulus

noncomputable section

open Bundle Manifold DifferentialGeometry Set Filter MeasureTheory
open scoped Bundle Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianArea_eq_zero_of_comp_curve
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {gamma : ℝ → M}
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ gamma)
    {φ : ℂ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (U : Set ℂ) :
    riemannianArea g (gamma ∘ φ) U = 0 := by
  have hder : ∀ᵐ z ∂volume, DifferentiableAt ℝ φ z := hφ.ae_differentiableAt
  have hzero : ∀ᵐ z ∂volume.restrict U,
      riemannianAreaDensity g (gamma ∘ φ) z = 0 := by
    filter_upwards [ae_restrict_of_ae hder] with z hz
    exact riemannianAreaDensity_comp_curve_eq_zero g
      (hgamma.mdifferentiableAt (by simp)) hz.mdifferentiableAt
  change (∫ z in U, riemannianAreaDensity g (gamma ∘ φ) z) = 0
  rw [integral_congr_ae hzero]
  simp

end DifferentialGeometry.Geometry

end
