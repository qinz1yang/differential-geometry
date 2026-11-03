module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasFDerivAt_norm_aux {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hsq : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hcomp := hsqrt.hasFDerivAt.comp x hsq
  have hfun : (Real.sqrt ∘ fun y : E => ‖y‖ ^ 2) = fun y : E => ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at hcomp
  have hf' : ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (‖x‖ ^ 2))) ∘SL
      (2 • innerSL ℝ x) = innerSL ℝ (‖x‖⁻¹ • x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_apply]
    rw [Real.sqrt_sq (norm_nonneg x), nsmul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hf'] at hcomp
  exact hcomp

private noncomputable def normalizeDeriv (x : E) : E →L[ℝ] E :=
  ‖x‖⁻¹ • ContinuousLinearMap.id ℝ E +
    ((innerSL ℝ (‖x‖⁻¹ • x)).smulRight (-(‖x‖⁻¹) ^ 2)).smulRight x

private theorem hasFDerivAt_normalize {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖⁻¹ • y) (normalizeDeriv x) x := by
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(‖x‖⁻¹) ^ 2) ‖x‖ := by
    have h := hasDerivAt_inv (x := ‖x‖) (norm_ne_zero_iff.mpr hx)
    simpa [inv_pow] using h
  have hcomp := hinv.hasFDerivAt.comp x (hasFDerivAt_norm_aux hx)
  have hc : HasFDerivAt (fun y : E => ‖y‖⁻¹)
      ((innerSL ℝ (‖x‖⁻¹ • x)).smulRight (-(‖x‖⁻¹) ^ 2)) x := by
    rw [ContinuousLinearMap.toSpanSingleton_comp] at hcomp
    exact hcomp
  have hf : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_id x
  have h := hc.smul hf
  have hfun : ((fun y : E => ‖y‖⁻¹) • (fun y : E => y)) =
      fun y : E => ‖y‖⁻¹ • y := by
    funext y
    rfl
  exact h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

theorem fderiv_normalize_apply {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (fun y : E => ‖y‖⁻¹ • y) x v =
      ‖x‖⁻¹ • v - (‖x‖ ^ 3)⁻¹ • (inner ℝ x v) • x := by
  rw [(hasFDerivAt_normalize hx).fderiv]
  simp only [normalizeDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]
  have hcoef : ‖x‖⁻¹ * inner ℝ x v * -(‖x‖⁻¹) ^ 2 =
      -((‖x‖ ^ 3)⁻¹ * inner ℝ x v) := by
    rw [← inv_pow]
    ring
  rw [hcoef, sub_eq_add_neg, neg_smul, mul_smul]

end DifferentialGeometry.Analysis
