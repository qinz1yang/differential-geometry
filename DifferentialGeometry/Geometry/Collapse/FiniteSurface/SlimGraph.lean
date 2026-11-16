module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Collapse

theorem slimChart_constants {Δ σ β : ℝ} (hΔ : 1 ≤ Δ) (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 100)
    (hβ : β ≤ 1) :
    Real.sqrt ((19 * (10 ^ 6 * Δ) / 20) ^ 2 + (10 ^ 3 * Δ) ^ 2) < 96 / 100 * (10 ^ 6 * Δ) ∧
    Real.sqrt ((19 * (10 ^ 6 * Δ) / 20 + 2 * (10 ^ 6 * Δ)) ^ 2 + (10 ^ 3 * Δ) ^ 2) <
      3 * (10 ^ 6 * Δ) ∧
    Real.sqrt ((9 * (10 ^ 6 * Δ) / 10 + Δ / 100) ^ 2 + (10 ^ 3 * Δ) ^ 2) + β <
      91 / 100 * (10 ^ 6 * Δ) ∧
    2 * (Δ / 100) < 19 * (10 ^ 6 * Δ) / 20 - 9 * (10 ^ 6 * Δ) / 10 ∧
    9 * (10 ^ 6 * Δ) / 10 + 3 * (Δ / 100) < 19 * (10 ^ 6 * Δ) / 20 ∧
    4 * (10 ^ 6 * Δ) < 10 ^ 6 * Δ / σ := by
  have hΔ0 : 0 < Δ := by linarith
  have hΔsq : 0 < Δ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, by linarith, by linarith, ?_⟩
  · rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  · rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  · have hpos : 0 < 91 / 100 * (10 ^ 6 * Δ) - β := by linarith
    have hlow : 909999 * Δ ≤ 91 / 100 * (10 ^ 6 * Δ) - β := by linarith
    have hsq : (909999 * Δ) ^ 2 ≤ (91 / 100 * (10 ^ 6 * Δ) - β) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have : Real.sqrt ((9 * (10 ^ 6 * Δ) / 10 + Δ / 100) ^ 2 + (10 ^ 3 * Δ) ^ 2) <
        91 / 100 * (10 ^ 6 * Δ) - β := by
      rw [Real.sqrt_lt' hpos]
      nlinarith
    linarith
  · rw [lt_div_iff₀ hσ₀]
    nlinarith

end DifferentialGeometry.Geometry.Collapse
