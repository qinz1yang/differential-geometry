module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem two_mul_sq_le_card_mul_slope_add_half_of_trace_bound {R R' Q b beta n : ℝ}
    (hn : 0 ≤ n) (hRQ : R ^ 2 ≤ n * Q) (hb : |b| ≤ beta)
    (hR' : R' = 2 * Q - b / 2) :
    2 * R ^ 2 ≤ n * (R' + beta / 2) := by
  have hb' : b ≤ beta := (abs_le.mp hb).2
  have hnonneg : 0 ≤ n * (beta - b) := mul_nonneg hn (sub_nonneg.mpr hb')
  rw [hR']
  nlinarith only [hRQ, hnonneg]

end DifferentialGeometry.Analysis
