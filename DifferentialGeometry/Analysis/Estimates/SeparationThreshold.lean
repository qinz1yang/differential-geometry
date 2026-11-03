module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem theta_mul_le_and_four_mul_lt_of_neck_scale_bound {N Q R S θ₀ Cg Ct : ℝ}
    (hR : 0 < R) (hRQ : R ≤ Q) (hS : N * max N Q ≤ S)
    (hN4 : 4 * max (max 1 Cg) 1 < N)
    (hNθ : θ₀ * (max (max 1 Cg) 1 * (2 * max Ct 1)) ≤ N) :
    θ₀ * R ≤ 1 / (2 * max Ct 1) / max (max 1 Cg) 1 * S ∧
      2 * (2 * (max (max 1 Cg) 1 * R)) < S := by
  have hM1 : (1 : ℝ) ≤ max (max 1 Cg) 1 := le_max_right _ _
  have hN0 : 0 < N := by linarith
  have hNR : N * R ≤ S := by
    have h1 : N * R ≤ N * max N Q :=
      mul_le_mul_of_nonneg_left (hRQ.trans (le_max_right _ _)) hN0.le
    linarith
  refine ⟨?_, ?_⟩
  · have hpos : 0 < 2 * max Ct 1 * max (max 1 Cg) 1 := by positivity
    rw [div_div, one_div_mul_eq_div, le_div_iff₀ hpos]
    have h2 : θ₀ * (max (max 1 Cg) 1 * (2 * max Ct 1)) * R ≤ N * R :=
      mul_le_mul_of_nonneg_right hNθ hR.le
    nlinarith
  · have h3 : 4 * max (max 1 Cg) 1 * R < N * R := mul_lt_mul_of_pos_right hN4 hR
    linarith

end DifferentialGeometry
