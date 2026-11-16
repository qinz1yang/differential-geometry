module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.MetricDistortion
public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner
public import DifferentialGeometry.Geometry.Comparison.Distortion

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Collapse

variable {Z : Type*} [PseudoMetricSpace Z]

theorem two_mul_le_three_mul_of_translation {z₀ : Z} {q : Z → ℝ} {δ s : ℝ} (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hs : 0 ≤ s) (hs10 : s ≤ 10) {γ : ℝ → Z} (hγ0 : γ 0 = z₀)
    (hγ : ∀ t ∈ Icc 0 (2 * s), ∀ t' ∈ Icc 0 (2 * s), dist (γ t) (γ t') = |t - t'|)
    (τ : Z ≃ᵢ Z) (hτ0 : τ z₀ = γ s) (hτs : τ (γ s) = γ (2 * s)) :
    2 * s ≤ 3 * δ := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * s) := ⟨le_refl 0, by linarith⟩
  have hs' : s ∈ Icc 0 (2 * s) := ⟨hs, by linarith⟩
  have h2s : 2 * s ∈ Icc 0 (2 * s) := ⟨by linarith, le_refl _⟩
  have hda : dist z₀ (γ s) = s := by
    rw [← hγ0, hγ 0 h0 s hs', zero_sub, abs_neg, abs_of_nonneg hs]
  have hdb : dist z₀ (γ (2 * s)) = 2 * s := by
    rw [← hγ0, hγ 0 h0 (2 * s) h2s, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  set p := τ.symm z₀
  have hp : dist z₀ p = s := by
    rw [← τ.dist_eq z₀ p, hτ0, show τ p = z₀ from τ.apply_symm_apply z₀, dist_comm, hda]
  have hpa : dist p (γ s) = 2 * s := by
    rw [← τ.dist_eq p (γ s), show τ p = z₀ from τ.apply_symm_apply z₀, hτs, hdb]
  have := DifferentialGeometry.Geometry.dist_le_three_mul_of_level hq0 hqnn hdist hs10 hp hda
  rwa [hpa] at this

theorem false_of_translation_of_lt {z₀ : Z} {q : Z → ℝ} {δ : ℝ} (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hδ : δ < 5 / 3) {γ : ℝ → Z} (hγ0 : γ 0 = z₀)
    (hγ : ∀ t ∈ Icc 0 5, ∀ t' ∈ Icc 0 5, dist (γ t) (γ t') = |t - t'|)
    (τ : Z ≃ᵢ Z) (hτ0 : τ z₀ = γ (5 / 2)) (hτs : τ (γ (5 / 2)) = γ 5) : False := by
  have h5 : (2 : ℝ) * (5 / 2) = 5 := by norm_num
  have h := two_mul_le_three_mul_of_translation (s := 5 / 2) hq0 hqnn hdist (by norm_num)
    (by norm_num) hγ0 (by rw [h5]; exact hγ) τ hτ0 (by rw [h5]; exact hτs)
  linarith

end DifferentialGeometry.Geometry.Collapse
