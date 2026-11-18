module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem half_mul_le_of_le_sub_of_sq_le {c σ t τ n ρ : ℝ} (hc : 0 < c)
    (hage : c * t - τ ≤ n ^ 2) (hn : n ^ 2 ≤ ρ ^ 2) (h4 : 4 * ρ ^ 2 ≤ c * σ)
    (ht : 3 / 4 * σ < t) (hτ : τ / c ≤ σ) : c * σ / 2 ≤ τ ∧ τ ≤ c * σ := by
  have h1 := mul_lt_mul_of_pos_left ht hc
  rw [div_le_iff₀ hc] at hτ
  constructor
  · linarith only [h1, hage, hn, h4]
  · linarith only [hτ]

theorem le_inv_of_mul_le_one {x y : ℝ} (hy : 0 < y) (h : x * y ≤ 1) : x ≤ y⁻¹ := by
  calc x = x * y * y⁻¹ := by field_simp
    _ ≤ 1 * y⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.2 hy.le)
    _ = y⁻¹ := one_mul _

theorem le_mul_of_inv_le_of_mul_le {Cb M Qs s : ℝ} (hCb : 0 < Cb) (hM : Cb⁻¹ ≤ M)
    (hQs : 0 ≤ Qs) (h : M * Qs ≤ s) : Qs ≤ Cb * s := by
  have h1 : Cb⁻¹ * Qs ≤ s := (mul_le_mul_of_nonneg_right hM hQs).trans h
  have h2 := mul_le_mul_of_nonneg_left h1 hCb.le
  rwa [← mul_assoc, mul_inv_cancel₀ hCb.ne', one_mul] at h2

theorem mul_le_of_mul_lt_of_le_mul {a sp r acc c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : a * r < acc)
    (hsp : sp ≤ r * c) : a * sp ≤ acc * c := by
  calc a * sp ≤ a * (r * c) := mul_le_mul_of_nonneg_left hsp ha
    _ = (a * r) * c := by ring
    _ ≤ acc * c := mul_le_mul_of_nonneg_right h1.le hc

theorem sq_le_div_of_le_div_of_le {ρ R c N : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hN : 0 < N)
    (hsel : R ≤ c / ρ ^ 2) (hNR : N ≤ R) : ρ ^ 2 ≤ c / N := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : R * ρ ^ 2 ≤ c := (le_div_iff₀ hρ2).mp hsel
  have hc : 0 ≤ c := le_trans (by positivity) h1
  have h2 : ρ ^ 2 ≤ c / R := by
    rw [le_div_iff₀ hR]
    linarith
  exact h2.trans (div_le_div_of_nonneg_left hc hN hNR)

end DifferentialGeometry.Analysis
