module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace Analysis
namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_le_of_abs_inner_le_mul {x : E} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ y : E, |inner ℝ x y| ≤ A * ‖y‖) : ‖x‖ ≤ A := by
  by_cases hx : x = 0
  · simpa only [hx, norm_zero] using hA
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxle := h x
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖x‖)] at hxle
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hxle) hxpos

end InnerProductSpace
end Analysis
end DifferentialGeometry
