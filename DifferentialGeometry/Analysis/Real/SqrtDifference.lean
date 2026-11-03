module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis.Real

theorem abs_sub_le_two_mul_sqrt_mul_of_abs_sqrt_sub_le
    {x y U C : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hU : 0 ≤ U)
    (hxU : x ≤ U) (hyU : y ≤ U)
    (h : |Real.sqrt x - Real.sqrt y| ≤ C) :
    |x - y| ≤ 2 * Real.sqrt U * C := by
  have hfac : x - y =
      (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  have hsum : Real.sqrt x + Real.sqrt y ≤ 2 * Real.sqrt U := by
    have hxU' := Real.sqrt_le_sqrt hxU
    have hyU' := Real.sqrt_le_sqrt hyU
    have hsqrtU_sq : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU
    nlinarith [hxU', hyU', hsqrtU_sq]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans h
  calc
    |x - y| = |(Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)| := by
      rw [hfac]
    _ = |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    _ ≤ C * (2 * Real.sqrt U) :=
      mul_le_mul h hsum (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC0
    _ = 2 * Real.sqrt U * C := by ring

end DifferentialGeometry.Analysis.Real
