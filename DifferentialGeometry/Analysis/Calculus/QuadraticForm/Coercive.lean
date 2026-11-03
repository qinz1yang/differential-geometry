module

public import Mathlib.Analysis.Normed.Operator.Bilinear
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

theorem norm_le_of_coercive_bilin_eq
    (C : F →L[ℝ] F →L[ℝ] ℝ) (e : E ≃L[ℝ] F) (T : F) (R : E →L[ℝ] ℝ)
    {α γ : ℝ} (hα : 0 < α)
    (hC : ∀ q, α * ‖q‖ ^ 2 ≤ C q q)
    (he : ‖(e.symm : F →L[ℝ] E)‖ ≤ γ)
    (hpair : ∀ w, C T (e w) = R w) :
    ‖T‖ ≤ γ / α * ‖R‖ := by
  let w : E := e.symm T
  have hew : e w = T := e.apply_symm_apply T
  have hγ : 0 ≤ γ := (norm_nonneg (e.symm : F →L[ℝ] E)).trans he
  have hw : ‖w‖ ≤ γ * ‖T‖ := by
    calc
      ‖w‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖T‖ :=
        ContinuousLinearMap.le_opNorm (e.symm : F →L[ℝ] E) T
      _ ≤ γ * ‖T‖ := mul_le_mul_of_nonneg_right he (norm_nonneg T)
  have hRw : ‖R w‖ ≤ γ * ‖R‖ * ‖T‖ := by
    calc
      ‖R w‖ ≤ ‖R‖ * ‖w‖ := ContinuousLinearMap.le_opNorm R w
      _ ≤ ‖R‖ * (γ * ‖T‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg R)
      _ = γ * ‖R‖ * ‖T‖ := by ring
  have hsq : α * ‖T‖ ^ 2 ≤ γ * ‖R‖ * ‖T‖ := by
    calc
      α * ‖T‖ ^ 2 ≤ C T T := hC T
      _ = C T (e w) := by rw [hew]
      _ = R w := hpair w
      _ ≤ ‖R w‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (R w)
      _ ≤ γ * ‖R‖ * ‖T‖ := hRw
  have hlin : α * ‖T‖ ≤ γ * ‖R‖ := by
    by_cases hT : ‖T‖ = 0
    · rw [hT, mul_zero]
      exact mul_nonneg hγ (norm_nonneg R)
    · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
      have hsq' : (α * ‖T‖) * ‖T‖ ≤ (γ * ‖R‖) * ‖T‖ := by
        calc
          (α * ‖T‖) * ‖T‖ = α * ‖T‖ ^ 2 := by ring
          _ ≤ γ * ‖R‖ * ‖T‖ := hsq
          _ = (γ * ‖R‖) * ‖T‖ := by ring
      exact le_of_mul_le_mul_right hsq' hTpos
  have hdiv : ‖T‖ ≤ (γ * ‖R‖) / α := by
    refine (le_div_iff₀ hα).mpr ?_
    rw [mul_comm ‖T‖ α]
    exact hlin
  calc
    ‖T‖ ≤ (γ * ‖R‖) / α := hdiv
    _ = γ / α * ‖R‖ := by ring

end QuadraticForm
end Calculus
end Analysis
end DifferentialGeometry
