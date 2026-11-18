module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Real

theorem one_le_sin_add_cos {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) :
    1 ≤ Real.sin θ + Real.cos θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have hsq : 1 ≤ (Real.sin θ + Real.cos θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hs.le hc]
  have hnonneg : 0 ≤ Real.sin θ + Real.cos θ := by linarith [hs.le, hc]
  exact (sq_le_sq₀ zero_le_one hnonneg).mp (by simpa using hsq)

theorem angle_open_combo_swap {τ x y : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hx : 0 < x ∧ x < Real.pi) (hy : 0 < y ∧ y < Real.pi) :
    0 < τ * x + (1 - τ) * y ∧ τ * x + (1 - τ) * y < Real.pi := by
  constructor
  · rcases eq_or_lt_of_le h0 with rfl | hτ
    · simpa using hy.1
    · have hx0 : 0 < τ * x := mul_pos hτ hx.1
      have hy0 : 0 ≤ (1 - τ) * y := mul_nonneg (sub_nonneg.2 h1) hy.1.le
      linarith
  · rcases eq_or_lt_of_le h0 with rfl | hτ
    · simpa using hy.2
    · rcases lt_or_eq_of_le h1 with hτ1 | rfl
      · have hx' : τ * x < τ * Real.pi := mul_lt_mul_of_pos_left hx.2 hτ
        have hy' : (1 - τ) * y < (1 - τ) * Real.pi :=
          mul_lt_mul_of_pos_left hy.2 (sub_pos.2 hτ1)
        nlinarith
      · simpa using hx.2

theorem div_two_le_pi_of_le_pi_div_two (θ : ℝ) (h0 : 0 < θ) (h : θ ≤ Real.pi / 2) :
    θ / 2 ≤ Real.pi := by
  linarith [Real.pi_pos]

end DifferentialGeometry.Analysis.Real
