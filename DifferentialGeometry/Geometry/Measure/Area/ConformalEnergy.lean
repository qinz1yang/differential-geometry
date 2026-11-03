module

public import DifferentialGeometry.Geometry.Measure.Area.ChangeOfFrame
public import DifferentialGeometry.Geometry.Measure.Area.Regularization
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem diskMapEnergyDensity_comp_le_abs_det_mul_areaDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Q : ℂ → M}
    (Ω : TopologicalSpace.Opens ℂ) (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (heq : ∀ (x : Ω) (v w : ℂ), h.inner x v w =
      pullbackMetricCoefficients g Q x.1 v w + δ * inner ℝ v w)
    {φ : ℂ → ℂ} {z : ℂ} (hz : φ z ∈ Ω)
    (hQ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q (φ z))
    (hφ : DifferentiableAt ℝ φ z)
    (hc : ∃ c : ℝ, ∀ v : ℂ,
      h.inner ⟨φ z, hz⟩ (fderiv ℝ φ z v) (fderiv ℝ φ z v) = c * Complex.normSq v) :
    diskMapEnergyDensity g (Q ∘ φ) z ≤
      |(fderiv ℝ φ z).toLinearMap.det| * regularizedPullbackAreaDensity g Q δ (φ z) := by
  obtain ⟨c, hc⟩ := hc
  let x : Ω := ⟨φ z, hz⟩
  let A := fderiv ℝ φ z
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := h.inner x
  have h1 := hc 1
  rw [Complex.normSq_one, mul_one] at h1
  change B (A 1) (A 1) = c at h1
  have hI := hc Complex.I
  rw [Complex.normSq_I, mul_one] at hI
  change B (A Complex.I) (A Complex.I) = c at hI
  have horth : B (A 1) (A Complex.I) = 0 := by
    have hsum := hc (1 + Complex.I)
    change B (A (1 + Complex.I)) (A (1 + Complex.I)) = _ at hsum
    simp only [map_add, _root_.add_apply] at hsum
    have hs : B (A Complex.I) (A 1) = B (A 1) (A Complex.I) := h.symm x _ _
    rw [hs, h1, hI] at hsum
    norm_num [Complex.normSq_apply] at hsum
    linarith
  have harea : c = |A.toLinearMap.det| * regularizedPullbackAreaDensity g Q δ (φ z) := by
    have hj := tangentTwoJacobian_of_conformal h horth (h1.trans hI.symm)
    have hf := tangentTwoJacobian_comp_complex h (x := x) (ContinuousLinearMap.id ℝ ℂ) A
    change tangentTwoJacobian h (A 1) (A Complex.I) =
      |A.toLinearMap.det| * tangentTwoJacobian h (1 : ℂ) Complex.I at hf
    rw [hj] at hf
    change B (A 1) (A 1) = _ at hf
    rw [h1] at hf
    rw [regularizedPullbackAreaDensity_eq_sqrt_metric_gram g Ω h δ heq x]
    exact hf
  have hbound (v : ℂ) : pullbackMetricCoefficients g Q (φ z) (A v) (A v) ≤
      h.inner x (A v) (A v) := by
    rw [heq]
    exact le_add_of_nonneg_right (mul_nonneg hδ (real_inner_self_nonneg))
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (Q ∘ φ) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q (φ z)).comp A := by
    rw [mfderiv_comp z hQ hφ.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have henergy : diskMapEnergyDensity g (Q ∘ φ) z =
      (pullbackMetricCoefficients g Q (φ z) (A 1) (A 1) +
        pullbackMetricCoefficients g Q (φ z) (A Complex.I) (A Complex.I)) / 2 := by
    simp only [diskMapEnergyDensity, diskMapPartial, hchain,
      pullbackMetricCoefficients_apply, Function.comp_apply]
    rfl
  rw [henergy, ← harea]
  have hb1 := hbound 1
  have hbI := hbound Complex.I
  change _ ≤ B (A 1) (A 1) at hb1
  change _ ≤ B (A Complex.I) (A Complex.I) at hbI
  rw [h1] at hb1
  rw [hI] at hbI
  linarith

end DifferentialGeometry.Geometry

end

