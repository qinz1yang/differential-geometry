module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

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
