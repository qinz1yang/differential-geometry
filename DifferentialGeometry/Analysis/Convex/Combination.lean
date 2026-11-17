module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis

theorem pos_convex_add {s X : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hX : 0 < X) :
    0 < (1 - s) * X + s := by
  rcases eq_or_lt_of_le hs1 with h | h
  · rw [h]
    norm_num
  · nlinarith [mul_pos (sub_pos.mpr h) hX]
end DifferentialGeometry.Analysis
