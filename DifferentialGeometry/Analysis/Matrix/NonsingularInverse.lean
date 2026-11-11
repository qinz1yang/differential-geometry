module

public import Mathlib.Algebra.GroupWithZero.Invertible
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace DifferentialGeometry.Analysis

variable {n : ℕ}

theorem inv_smul_matrix_of_ne_zero {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · let invertible_LFR28R12 : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul A c h, invOf_eq_inv]
  · have h' : ¬IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or, not_not, not_not]
      exact Or.inr (by simpa only [isUnit_iff_ne_zero, not_not] using h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

end DifferentialGeometry.Analysis
