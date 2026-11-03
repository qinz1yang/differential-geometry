module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse

theorem joint_block_budget {N P Δ Λ : ℝ} (hN : 0 ≤ N) (hP : 1 ≤ P) (hΔ : 1 ≤ Δ) (hΛ0 : 0 ≤ Λ)
    (hΔΛ : Δ * Λ ≤ 1 / 10) :
    (22 * P + 25 / 2 * N * P ^ 2) / Δ ≤ 40 * (N + 1) * P ^ 2 / Δ ∧
      2 + (9 * Δ + 1) * (40 * (N + 1) * P ^ 2 / Δ + Λ) ≤ 500 * (N + 1) * P ^ 2 := by
  have hΔ0 : 0 < Δ := by linarith
  have hP2 : P ≤ P ^ 2 := by nlinarith
  refine ⟨div_le_div_of_nonneg_right (by nlinarith) hΔ0.le, ?_⟩
  have hk : 0 ≤ 40 * (N + 1) * P ^ 2 := by positivity
  have h1 : (9 * Δ + 1) * (40 * (N + 1) * P ^ 2 / Δ) ≤ 10 * (40 * (N + 1) * P ^ 2) := by
    rw [mul_div_assoc', div_le_iff₀ hΔ0]
    nlinarith
  have h2 : (9 * Δ + 1) * Λ ≤ 1 := by nlinarith
  have hP1 : 1 ≤ (N + 1) * P ^ 2 := by nlinarith
  nlinarith

theorem early_derivative_constant {N P Λ B BE : ℝ} (hN : 0 ≤ N) (hP : 1 ≤ P) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 1) (hB0 : 0 ≤ B) (hB : B ≤ 2 + 80 * P) (hBE0 : 0 ≤ BE)
    (hBE : BE ≤ 500 * (N + 1) * P ^ 2) :
    Real.sqrt (Λ ^ 2 + (N + 1) * B ^ 2 + BE ^ 2) ≤ 1000 * (N + 2) * P ^ 2 := by
  rw [Real.sqrt_le_left (by positivity)]
  have hB' : B ≤ 82 * P := by linarith
  have hBsq : B ^ 2 ≤ 6724 * P ^ 2 := by nlinarith
  have hBEsq : BE ^ 2 ≤ 250000 * (N + 1) ^ 2 * (P ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ hBE0 hBE 2
    nlinarith
  have hP2 : 1 ≤ P ^ 2 := by nlinarith
  have hQ : 1 ≤ (N + 2) * P ^ 2 := by nlinarith
  have hΛsq : Λ ^ 2 ≤ 1 := by nlinarith
  have h1 : (N + 1) * B ^ 2 ≤ 6724 * ((N + 2) * P ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hBsq (by linarith : (0 : ℝ) ≤ N + 1)
    nlinarith
  have h2 : BE ^ 2 ≤ 250000 * ((N + 2) * P ^ 2) ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ ((N + 2) * P ^ 2) ^ 2 := by nlinarith
  nlinarith

end DifferentialGeometry.Geometry.Collapse
