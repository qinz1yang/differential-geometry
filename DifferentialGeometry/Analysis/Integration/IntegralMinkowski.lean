module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ENNReal

theorem ofReal_sqrt_add_mul_sq_le_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} {A B : α → ℝ} {X Y κ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hκ : 0 ≤ κ) (hB : ∀ t, 0 ≤ B t)
    (hXA : ENNReal.ofReal X ≤ ∫⁻ t in s, ENNReal.ofReal |A t| ∂μ)
    (hYB : ENNReal.ofReal Y ≤ ∫⁻ t in s, ENNReal.ofReal (B t) ∂μ) :
    ENNReal.ofReal (Real.sqrt (X ^ 2 + κ * Y ^ 2)) ≤
      ∫⁻ t in s, ENNReal.ofReal (Real.sqrt (A t ^ 2 + κ * B t ^ 2)) ∂μ := by
  set N : ℝ := Real.sqrt (X ^ 2 + κ * Y ^ 2) with hN
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (X ^ 2 + κ * Y ^ 2)) with h0 | hpos
  · rw [hN, ← h0, ENNReal.ofReal_zero]
    exact bot_le
  rw [← hN] at hpos
  have hNsq : N ^ 2 = X ^ 2 + κ * Y ^ 2 := Real.sq_sqrt (by positivity)
  have hpt : ∀ t, X / N * |A t| + κ * Y / N * B t ≤
      Real.sqrt (A t ^ 2 + κ * B t ^ 2) := by
    intro t
    have hS := Real.sq_sqrt (show 0 ≤ A t ^ 2 + κ * B t ^ 2 by positivity)
    have hS0 := Real.sqrt_nonneg (A t ^ 2 + κ * B t ^ 2)
    have hA2 : |A t| ^ 2 = A t ^ 2 := sq_abs _
    have hcs : X * |A t| + κ * Y * B t ≤ N * Real.sqrt (A t ^ 2 + κ * B t ^ 2) := by
      have hsq : (X * |A t| + κ * Y * B t) ^ 2 ≤
          (N * Real.sqrt (A t ^ 2 + κ * B t ^ 2)) ^ 2 := by
        rw [mul_pow, hNsq, hS]
        nlinarith [mul_nonneg hκ (sq_nonneg (X * B t - Y * |A t|))]
      exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hpos]
    linarith
  have hXN : 0 ≤ X / N := div_nonneg hX hpos.le
  have hYN : 0 ≤ κ * Y / N := div_nonneg (mul_nonneg hκ hY) hpos.le
  calc ENNReal.ofReal N = ENNReal.ofReal (X / N) * ENNReal.ofReal X +
        ENNReal.ofReal (κ * Y / N) * ENNReal.ofReal Y := by
        rw [← ENNReal.ofReal_mul hXN, ← ENNReal.ofReal_mul hYN,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        exact hNsq
    _ ≤ ENNReal.ofReal (X / N) * (∫⁻ t in s, ENNReal.ofReal |A t| ∂μ) +
        ENNReal.ofReal (κ * Y / N) * ∫⁻ t in s, ENNReal.ofReal (B t) ∂μ :=
        add_le_add (mul_le_mul' le_rfl hXA) (mul_le_mul' le_rfl hYB)
    _ ≤ (∫⁻ t in s, ENNReal.ofReal (X / N) * ENNReal.ofReal |A t| ∂μ) +
        ∫⁻ t in s, ENNReal.ofReal (κ * Y / N) * ENNReal.ofReal (B t) ∂μ :=
        add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _)
    _ ≤ ∫⁻ t in s, (ENNReal.ofReal (X / N) * ENNReal.ofReal |A t| +
        ENNReal.ofReal (κ * Y / N) * ENNReal.ofReal (B t)) ∂μ := le_lintegral_add _ _
    _ ≤ ∫⁻ t in s, ENNReal.ofReal (Real.sqrt (A t ^ 2 + κ * B t ^ 2)) ∂μ := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_mul hXN, ← ENNReal.ofReal_mul hYN,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hYN (hB t))]
        exact ENNReal.ofReal_le_ofReal (hpt t)

end ENNReal
