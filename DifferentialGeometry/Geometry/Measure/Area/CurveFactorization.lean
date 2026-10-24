import Mathlib.Analysis.Calculus.Rademacher
import DifferentialGeometry.Geometry.Measure.Area.Manifold

noncomputable section

open Bundle Manifold DifferentialGeometry Set Filter MeasureTheory
open scoped Bundle Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem tangentTwoJacobian_smul_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x : M}
    (v : TangentSpace 𝓘(ℝ, E) x) (a b : ℝ) :
    tangentTwoJacobian g (a • v) (b • v) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [tangentTwoJacobian]
  · have h : b • v = (b / a) • (a • v) := by rw [smul_smul, div_mul_cancel₀ b ha]
    rw [h, tangentTwoJacobian_smul_self]

private theorem riemannianAreaDensity_comp_curve_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : ℝ → M} {φ : ℂ → ℝ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f (φ z))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z) :
    riemannianAreaDensity g (f ∘ φ) z = 0 := by
  let A : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E) (f (φ z)) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f (φ z)
  let B : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ φ) z = A.comp B := by
    rw [mfderiv_comp z hf hφ]
    rfl
  have hval (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ φ) z v = (B v) • A 1 := by
    rw [hchain]
    change A (B v) = (B v) • A 1
    simpa using ContinuousLinearMap.map_smul A (B v) (1 : ℝ)
  rw [riemannianAreaDensity, hval 1, hval Complex.I, tangentTwoJacobian_smul_smul]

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
