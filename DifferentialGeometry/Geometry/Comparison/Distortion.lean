module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry

open _root_.Metric

theorem half_le_three_mul_of_equilateral {X : Type*} [PseudoMetricSpace X]
    {y₁ y₂ y₃ : X} {q : X → ℝ} {s δ : ℝ}
    (h₁₂ : dist y₁ y₂ = s) (h₁₃ : dist y₁ y₃ = s) (h₂₃ : dist y₂ y₃ = s)
    (d₁₂ : |dist (q y₁) (q y₂) - s| ≤ δ)
    (d₁₃ : |dist (q y₁) (q y₃) - s| ≤ δ)
    (d₂₃ : |dist (q y₂) (q y₃) - s| ≤ δ) :
    s ≤ 3 * δ := by
  rw [← h₁₂, Real.dist_eq] at d₁₂
  rw [← h₁₃, Real.dist_eq] at d₁₃
  rw [← h₂₃, Real.dist_eq] at d₂₃
  have e₁₂ := abs_le.mp d₁₂
  have e₁₃ := abs_le.mp d₁₃
  have e₂₃ := abs_le.mp d₂₃
  rcases le_total (q y₁) (q y₂) with a | a <;> rcases le_total (q y₂) (q y₃) with b | b <;>
    rcases le_total (q y₁) (q y₃) with c | c <;>
    simp only [abs_of_nonneg (sub_nonneg.mpr a), abs_of_nonpos (sub_nonpos.mpr a),
      abs_of_nonneg (sub_nonneg.mpr b), abs_of_nonpos (sub_nonpos.mpr b),
      abs_of_nonneg (sub_nonneg.mpr c), abs_of_nonpos (sub_nonpos.mpr c)] at e₁₂ e₁₃ e₂₃ <;>
    linarith [e₁₂.1, e₁₂.2, e₁₃.1, e₁₃.2, e₂₃.1, e₂₃.2]

theorem not_exists_small_distortion_of_equilateral {X : Type*} [PseudoMetricSpace X]
    {y₁ y₂ y₃ : X} (h₁₂ : dist y₁ y₂ = 1 / 2) (h₁₃ : dist y₁ y₃ = 1 / 2)
    (h₂₃ : dist y₂ y₃ = 1 / 2) :
    ¬ ∃ (q : X → ℝ) (δ : ℝ), δ < 1 / 6 ∧ |dist (q y₁) (q y₂) - dist y₁ y₂| ≤ δ ∧
      |dist (q y₁) (q y₃) - dist y₁ y₃| ≤ δ ∧ |dist (q y₂) (q y₃) - dist y₂ y₃| ≤ δ := by
  rintro ⟨q, δ, hδ, d₁₂, d₁₃, d₂₃⟩
  have hside : (1 / 2 : ℝ) ≤ 3 * δ := by
    apply DifferentialGeometry.Geometry.half_le_three_mul_of_equilateral
      (s := 1 / 2) h₁₂ h₁₃ h₂₃
    · simpa only [h₁₂] using d₁₂
    · simpa only [h₁₃] using d₁₃
    · simpa only [h₂₃] using d₂₃
  linarith

variable {Z : Type*} [PseudoMetricSpace Z]

theorem dist_le_three_mul_of_level {z₀ x y : Z} {q : Z → ℝ} {δ ρ : ℝ} (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hρ : ρ ≤ 10) (hx : dist z₀ x = ρ) (hy : dist z₀ y = ρ) : dist x y ≤ 3 * δ := by
  have hz₀ : z₀ ∈ closedBall z₀ 10 := mem_closedBall_self (by linarith [dist_nonneg (x := z₀) (y := x)])
  have hxB : x ∈ closedBall z₀ 10 := by rw [mem_closedBall, dist_comm]; linarith
  have hyB : y ∈ closedBall z₀ 10 := by rw [mem_closedBall, dist_comm]; linarith
  have hqx := abs_le.mp (hdist z₀ hz₀ x hxB)
  have hqy := abs_le.mp (hdist z₀ hz₀ y hyB)
  have hqxy := abs_le.mp (hdist x hxB y hyB)
  rw [hq0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hqnn x hxB)] at hqx
  rw [hq0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hqnn y hyB)] at hqy
  rw [Real.dist_eq] at hqxy
  have habs : |q x - q y| ≤ 2 * δ := by rw [abs_le]; constructor <;> linarith
  linarith [hqxy.1]

end DifferentialGeometry.Geometry
