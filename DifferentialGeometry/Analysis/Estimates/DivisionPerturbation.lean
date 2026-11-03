module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem div_lt_of_lt_add_mul_of_le_mul_one_sub {A P s ρ c Δ k k' : ℝ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hc0 : 0 < c) (hc1 : c < 1)
    (hs : (1 - c) * ρ < s) (hA : A < P + c * ρ) (ht : P / ρ ≤ k * Δ)
    (hk : k * Δ + c ≤ k' * Δ * (1 - c)) (hk' : 0 ≤ k' * Δ) :
    A / s < k' * Δ := by
  have hcρ : 0 < c * ρ := mul_pos hc0 hρ
  have hΔρ : 0 < Δ * ρ := mul_pos hΔ hρ
  have hs0 : 0 < s := lt_of_lt_of_le (mul_pos (sub_pos.mpr hc1) hρ) hs.le
  rw [div_lt_iff₀ hs0]
  have hP : P ≤ (k * Δ) * ρ := (div_le_iff₀ hρ).mp ht
  have h1 : A < (k * Δ + c) * ρ := by nlinarith [hcρ, hΔρ]
  have h2 : (k * Δ + c) * ρ ≤ k' * Δ * (1 - c) * ρ :=
    mul_le_mul_of_nonneg_right hk hρ.le
  rcases lt_or_eq_of_le hk' with hk'pos | hk'zero
  · have h4 : k' * Δ * ((1 - c) * ρ) < k' * Δ * s :=
      mul_lt_mul_of_pos_left hs hk'pos
    nlinarith
  · have hk'z : k' * Δ = 0 := hk'zero.symm
    have h3 : (k * Δ + c) * ρ ≤ 0 := by simpa [hk'z] using h2
    have hneg : A < 0 := lt_of_lt_of_le h1 h3
    simpa [hk'z] using hneg

end DifferentialGeometry.Analysis
