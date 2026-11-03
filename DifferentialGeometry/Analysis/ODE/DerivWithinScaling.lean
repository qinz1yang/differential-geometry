module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Algebra.Order.Field.Pointwise

@[expose] public section

open Set

theorem derivWithin_const_mul_comp_mul_le_sq
    {f : ℝ → ℝ} {c C t : ℝ} (hc : 0 < c)
    (h : |derivWithin f (Iic (c * t)) (c * t)| ≤ C * f (c * t) ^ 2) :
    |derivWithin (fun s => c * f (c * s)) (Iic t) t| ≤
      C * (c * f (c * t)) ^ 2 := by
  have hderiv : derivWithin (fun s => c * f (c * s)) (Iic t) t =
      c * (c * derivWithin f (Iic (c * t)) (c * t)) := by
    change derivWithin (fun s => c • f (c * s)) (Iic t) t =
      c * (c * derivWithin f (Iic (c * t)) (c * t))
    rw [derivWithin_fun_const_smul_field]
    rw [derivWithin_comp_mul_left]
    rw [LinearOrderedField.smul_Iic hc]
    ring
  rw [hderiv, abs_mul, abs_mul, abs_of_pos hc]
  calc
    c * (c * |derivWithin f (Iic (c * t)) (c * t)|) =
        c ^ 2 * |derivWithin f (Iic (c * t)) (c * t)| := by ring
    _ ≤ c ^ 2 * (C * f (c * t) ^ 2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg c)
    _ = C * (c * f (c * t)) ^ 2 := by ring
