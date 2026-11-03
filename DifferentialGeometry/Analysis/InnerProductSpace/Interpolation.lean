module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

theorem norm_add_smul_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : E) (tau : ℝ) :
    ‖x + tau • (z - x)‖ ^ 2 =
      (1 - tau) * ‖x‖ ^ 2 + tau * ‖z‖ ^ 2 - tau * (1 - tau) * ‖z - x‖ ^ 2 := by
  have h1 : ‖x + tau • (z - x)‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * tau * ⟪x, z - x⟫_ℝ + tau ^ 2 * ‖z - x‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h2 : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
    calc ‖z‖ ^ 2 = ‖x + (z - x)‖ ^ 2 := by simp
      _ = _ := norm_add_sq_real _ _
  rw [h1, h2]
  ring
