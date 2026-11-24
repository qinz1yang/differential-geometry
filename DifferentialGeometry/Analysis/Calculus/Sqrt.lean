module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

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

section SqrtApproximation

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis

theorem abs_sub_sqrt_sq_add_sq_le {u r B A : ℝ} (hu : 0 < u) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hB : r ≤ B) (hAsq : A ^ 2 = u ^ 2 + r ^ 2) :
    0 ≤ A - u ∧ A - u ≤ B ^ 2 / (2 * u) := by
  have huA : u ≤ A := by nlinarith [sq_nonneg r]
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (A - u), sq_le_sq₀ hr (hr.trans hB) |>.mpr hB]

end DifferentialGeometry.Analysis
end
end SqrtApproximation
