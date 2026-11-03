module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem sq_mul_le_sqrt_sub_mul_sqrt {t theta c : ℝ} (ht : 0 < t) (hθt : theta ≤ t)
    (hct : c ^ 2 * t ≤ theta / 2) :
    c ^ 2 * t ≤ (Real.sqrt t - Real.sqrt (t - theta)) * Real.sqrt t := by
  have ht0 : 0 ≤ t := ht.le
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hθ0 : 0 ≤ theta := by linarith [mul_nonneg hc0 ht0]
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  have hs' : Real.sqrt (t - theta) ^ 2 = t - theta :=
    Real.sq_sqrt (sub_nonneg.mpr hθt)
  have hamgm : Real.sqrt (t - theta) * Real.sqrt t ≤ t - theta / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (t - theta) - Real.sqrt t)]
  have hmain : theta / 2 ≤
      (Real.sqrt t - Real.sqrt (t - theta)) * Real.sqrt t := by
    nlinarith
  exact hct.trans hmain

end DifferentialGeometry.Analysis
