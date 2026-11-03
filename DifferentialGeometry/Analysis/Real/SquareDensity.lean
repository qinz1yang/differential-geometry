module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Real

theorem exists_lt_sq_of_lt_sq {y k : ℝ} (hk : 0 < k) (h : y < k ^ 2) :
    ∃ a : ℝ, 0 < a ∧ a < k ∧ y < a ^ 2 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hmax_lt : max y 0 < k ^ 2 := max_lt h hk2
  have hmax_nonneg : 0 ≤ max y 0 := le_max_right y 0
  have hnum_pos : 0 < (max y 0 + k ^ 2) / 2 := by linarith
  refine ⟨Real.sqrt ((max y 0 + k ^ 2) / 2), Real.sqrt_pos.mpr hnum_pos, ?_, ?_⟩
  · rw [Real.sqrt_lt' hk]
    linarith
  · rw [Real.sq_sqrt hnum_pos.le]
    nlinarith [le_max_left y 0]

end DifferentialGeometry.Analysis.Real
