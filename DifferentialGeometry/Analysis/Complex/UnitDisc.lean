module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

namespace Complex

theorem ne_I_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : w ≠ I := by
  rintro rfl
  simp at hw

theorem re_one_sub_conj_mul_pos {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) :
    0 < (1 - conj c * w).re := by
  have hcw : ‖conj c * w‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hw) (norm_nonneg c))
      (by simpa using hc)
  have hre := re_le_norm (conj c * w)
  rw [sub_re, one_re]
  linarith

end Complex

end DifferentialGeometry.Analysis
