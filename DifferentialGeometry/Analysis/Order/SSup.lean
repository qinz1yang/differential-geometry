module

public import Mathlib.Basic.Real.Pointwise

@[expose] public section

noncomputable section

open scoped Pointwise

namespace DifferentialGeometry.Analysis

theorem sSup_image_const_mul {c : Real} (hc : 0 ≤ c) (A : Set Real) :
    sSup ((fun a : Real => c * a) '' A) = c * sSup A := by
  have himg : (fun a : Real => c * a) '' A = c • A := by
    simp only [← Set.image_smul, smul_eq_mul]
  rw [himg, Real.sSup_smul_of_nonneg hc A, smul_eq_mul]

end DifferentialGeometry.Analysis
