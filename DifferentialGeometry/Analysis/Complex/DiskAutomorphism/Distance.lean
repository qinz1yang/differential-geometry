module

public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem norm_sub_le_four_of_disc {v z : ℂ} (hv : ‖v‖ ≤ 1) (hz : 1 + conj v * z ≠ 0)
    (hw : ‖(z - v) / (1 + conj v * z)‖ ≤ 1 / 2) :
    ‖z - v‖ ≤ 4 * ‖(z - v) / (1 + conj v * z)‖ := by
  set w := (z - v) / (1 + conj v * z) with hwdef
  have h : w * (1 + conj v * z) = z - v := by
    rw [hwdef, div_mul_cancel₀ _ hz]
  have e : (z - v) * (1 - conj v * w) = w * (1 + conj v * v) := by
    linear_combination (-1 : ℂ) * h
  have h1 : ‖1 + conj v * v‖ ≤ 2 := by
    calc ‖1 + conj v * v‖ ≤ ‖(1 : ℂ)‖ + ‖conj v * v‖ := norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_mul, Complex.norm_conj]
        nlinarith only [hv, norm_nonneg v]
  have h2 : 1 / 2 ≤ ‖1 - conj v * w‖ := by
    have h2' := norm_sub_norm_le (1 : ℂ) (conj v * w)
    rw [norm_one, norm_mul, Complex.norm_conj] at h2'
    nlinarith only [h2', hv, hw, hwdef, norm_nonneg v, norm_nonneg w]
  have h3 := congrArg norm e
  rw [norm_mul, norm_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (z - v))
  have h5 := mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
  linarith only [h3, h4, h5]

end DifferentialGeometry.Analysis
