module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem abs_sqrt_sq_add_sq_sub_self_le {x eps : ℝ} (hx : 0 ≤ x) (heps : 0 ≤ eps) :
    |Real.sqrt (x ^ 2 + eps ^ 2) - x| ≤ eps := by
  have hleft : x ≤ Real.sqrt (x ^ 2 + eps ^ 2) := by
    calc
      x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
      _ ≤ Real.sqrt (x ^ 2 + eps ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg eps])
  have hright : Real.sqrt (x ^ 2 + eps ^ 2) ≤ x + eps := by
    apply (Real.sqrt_le_left (add_nonneg hx heps)).mpr
    nlinarith [mul_nonneg hx heps]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DifferentialGeometry.Analysis
