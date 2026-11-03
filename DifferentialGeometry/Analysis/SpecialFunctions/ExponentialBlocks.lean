module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Log
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Int

theorem clog_le_succ_of_le_mul {b : ℕ} (hb : 1 < b) {s t : ℝ} (ht : 0 < t)
    (h : t ≤ b * s) : Int.clog b t ≤ Int.clog b s + 1 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (zero_lt_one.trans hb)
  refine (Int.le_zpow_iff_clog_le hb ht).mp ?_
  calc t ≤ (b : ℝ) * s := h
    _ ≤ (b : ℝ) * (b : ℝ) ^ Int.clog b s :=
        mul_le_mul_of_nonneg_left (Int.self_le_zpow_clog hb s) hb0.le
    _ = (b : ℝ) ^ (Int.clog b s + 1) := by
        rw [zpow_add_one₀ hb0.ne']
        ring

end Int
