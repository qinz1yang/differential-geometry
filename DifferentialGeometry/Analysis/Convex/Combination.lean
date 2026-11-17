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

theorem convex_mem_slab {a b c s : ℝ} (hc : a < c ∧ c < b) (hs : a < s ∧ s < b)
    (τ : unitInterval) : a < (1 - (τ : ℝ)) * c + (τ : ℝ) * s ∧
      (1 - (τ : ℝ)) * c + (τ : ℝ) * s < b := by
  have h0 := τ.2.1
  have h1 := τ.2.2
  rcases le_total c s with hcs | hcs
  · constructor
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 hcs)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hcs)]
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hcs)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 hcs)]

end DifferentialGeometry.Analysis
