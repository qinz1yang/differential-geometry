module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Real

theorem sqrt_sq_add_div_le {d a r : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (har : a ≤ r) :
    Real.sqrt (r ^ 2 + d) / r ≤ Real.sqrt (a ^ 2 + d) / a := by
  have hr : 0 < r := ha.trans_le har
  have hradR : 0 ≤ r ^ 2 + d := add_nonneg (sq_nonneg r) hd
  have hradA : 0 ≤ a ^ 2 + d := add_nonneg (sq_nonneg a) hd
  have hsqR := Real.sq_sqrt hradR
  have hsqA := Real.sq_sqrt hradA
  have hasq : a ^ 2 ≤ r ^ 2 := (sq_le_sq₀ ha.le hr.le).mpr har
  have hprod := mul_le_mul_of_nonneg_left hasq hd
  apply (div_le_div_iff₀ hr ha).mpr
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) ha.le)
    (mul_nonneg (Real.sqrt_nonneg _) hr.le)).mp
  rw [mul_pow, mul_pow, hsqR, hsqA]
  nlinarith

end Real
