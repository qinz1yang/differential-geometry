module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry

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

end DifferentialGeometry.Geometry
