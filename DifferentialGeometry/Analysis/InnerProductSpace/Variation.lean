module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem inner_eq_zero_of_forall_norm_sq_le_norm_add_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (U V : H)
    (hmin : ∀ t : ℝ, ‖U‖ ^ 2 ≤ ‖U + t • V‖ ^ 2) : inner ℝ U V = 0 := by
  let q (t : ℝ) := ‖U‖ ^ 2 + 2 * t * inner ℝ U V + t ^ 2 * ‖V‖ ^ 2
  have heq (t : ℝ) : ‖U + t • V‖ ^ 2 = q t := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
    dsimp only [q]
    nlinarith [sq_abs t]
  have hloc : IsLocalMin q 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [q, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
      using (hmin t).trans_eq (heq t)
  have hderiv : HasDerivAt q (2 * inner ℝ U V) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (‖U‖ ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (inner ℝ U V))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖V‖ ^ 2)) using 1 <;> norm_num [q]
    rfl
  have hz := hloc.hasDerivAt_eq_zero hderiv
  linarith

end DifferentialGeometry.Analysis.InnerProductSpace

end
