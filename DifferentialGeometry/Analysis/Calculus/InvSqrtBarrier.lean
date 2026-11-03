module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem abs_fderivWithin_inv_sqrt_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {s : Set E} {x : E} {C a : ℝ}
    (hf : DifferentiableWithinAt ℝ f s x) (hpos : 0 < f x)
    (hs : UniqueDiffWithinAt ℝ s x) (v : E)
    (h : |fderivWithin ℝ f s x v| ≤ C * f x * Real.sqrt (f x) * a) :
    |fderivWithin ℝ (fun y => (Real.sqrt (f y))⁻¹) s x v| ≤ (C / 2) * a := by
  have hspos : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hpos
  have hsquare : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hpos.le
  have hconst : -(1 / (2 * Real.sqrt (f x))) / Real.sqrt (f x) ^ 2 =
      -(1 / (2 * (f x * Real.sqrt (f x)))) := by
    rw [hsquare]
    field_simp
  have hd : HasDerivAt (fun r : ℝ => (Real.sqrt r)⁻¹)
      (-(1 / (2 * (f x * Real.sqrt (f x))))) (f x) :=
    ((Real.hasDerivAt_sqrt hpos.ne').inv hspos.ne').congr_deriv hconst
  have hmf : HasFDerivWithinAt (fun y => (Real.sqrt (f y))⁻¹)
      (-(1 / (2 * (f x * Real.sqrt (f x)))) • fderivWithin ℝ f s x) s x := by
    refine (hd.hasFDerivAt.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, smul_apply]
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hval : fderivWithin ℝ (fun y => (Real.sqrt (f y))⁻¹) s x v =
      -(1 / (2 * (f x * Real.sqrt (f x)))) * fderivWithin ℝ f s x v :=
    DFunLike.congr_fun (hmf.fderivWithin hs) v
  have hden : 0 < 2 * (f x * Real.sqrt (f x)) := by positivity
  rw [hval, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hden),
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]
  calc
    |fderivWithin ℝ f s x v| ≤ C * f x * Real.sqrt (f x) * a := h
    _ = C / 2 * a * (2 * (f x * Real.sqrt (f x))) := by ring

theorem abs_fderiv_inv_sqrt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {C : ℝ} (hf : DifferentiableAt ℝ f x) (hpos : 0 < f x)
    (v : E) (h : |fderiv ℝ f x v| ≤ C * f x * Real.sqrt (f x) * ‖v‖) :
    |fderiv ℝ (fun y => (Real.sqrt (f y))⁻¹) x v| ≤ (C / 2) * ‖v‖ := by
  simpa only [fderivWithin_univ] using
    abs_fderivWithin_inv_sqrt_le (s := Set.univ) hf.differentiableWithinAt hpos
      uniqueDiffWithinAt_univ v (by simpa only [fderivWithin_univ] using h)

end DifferentialGeometry.Analysis.Calculus
