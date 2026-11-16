module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem flowExtinctionTime_sub_eq_exp (Tst : ℝ) (hTst : 0 < Tst) {t : ℝ} (ht : t < Tst) :
    Tst - t = Tst * Real.exp (-2 * (-(1 / 2) * Real.log (1 - t / Tst))) := by
  have hpos : 0 < 1 - t / Tst := by
    rw [sub_pos, div_lt_one hTst]
    exact ht
  rw [show -2 * (-(1 / 2) * Real.log (1 - t / Tst)) = Real.log (1 - t / Tst) by ring,
    Real.exp_log hpos]
  field_simp

end DifferentialGeometry.Analysis
