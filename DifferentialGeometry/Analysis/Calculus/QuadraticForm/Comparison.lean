module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace Analysis
namespace Calculus
namespace QuadraticForm

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem quadraticForm_isometry_opNorm_le
    (B : E →L[ℝ] E →L[ℝ] ℝ) (C : F →L[ℝ] F →L[ℝ] ℝ)
    (L : E →L[ℝ] F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hB : ∀ v, B v v ≤ β * ‖v‖ ^ 2)
    (hC : ∀ w, α * ‖w‖ ^ 2 ≤ C w w)
    (hiso : ∀ v, C (L v) (L v) = B v v) :
    ‖L‖ ≤ Real.sqrt (β / α) := by
  refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg (β / α)) ?_
  intro v
  have hratio : 0 ≤ β / α := div_nonneg hβ (le_of_lt hα)
  have hsquare : ‖L v‖ ^ 2 ≤ (Real.sqrt (β / α) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hratio]
    have hquad : α * ‖L v‖ ^ 2 ≤ α * ((β / α) * ‖v‖ ^ 2) := by
      calc
        α * ‖L v‖ ^ 2 ≤ C (L v) (L v) := hC (L v)
        _ = B v v := hiso v
        _ ≤ β * ‖v‖ ^ 2 := hB v
        _ = α * ((β / α) * ‖v‖ ^ 2) := by
          field_simp [ne_of_gt hα]
    exact le_of_mul_le_mul_left hquad hα
  exact le_of_sq_le_sq hsquare (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))

end QuadraticForm
end Calculus
end Analysis
end DifferentialGeometry
