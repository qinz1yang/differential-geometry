module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Geometry

theorem hasFDerivAt_inv_one_add_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℝ) (ha : 0 < a) (v : E) :
    HasFDerivAt (fun w : E => (1 + a ^ 2 * ‖w‖ ^ 2)⁻¹)
      ((-(2 * a ^ 2) / (1 + a ^ 2 * ‖v‖ ^ 2) ^ 2) • innerSL ℝ v) v := by
  have hden : 0 < 1 + a ^ 2 * ‖v‖ ^ 2 := by positivity
  have hbase : HasFDerivAt (fun w : E => 1 + a ^ 2 * ‖w‖ ^ 2)
      ((2 * a ^ 2) • innerSL ℝ v) v := by
    have h := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (a ^ 2)
    have h2 := h.const_add (1 : ℝ)
    have hderiv : a ^ 2 • 2 • innerSL ℝ v = (2 * a ^ 2) • innerSL ℝ v := by
      ext w
      simp
      ring
    simpa [hderiv] using h2
  have hderiv :
      ContinuousLinearMap.toSpanSingleton ℝ (-((1 + a ^ 2 * ‖v‖ ^ 2) ^ 2)⁻¹) ∘SL
          ((2 * a ^ 2) • innerSL ℝ v) =
        (-(2 * a ^ 2) / (1 + a ^ 2 * ‖v‖ ^ 2) ^ 2) • innerSL ℝ v := by
    ext w
    simp [ContinuousLinearMap.toSpanSingleton_apply, div_eq_mul_inv]
    ring
  have hinv := (hasFDerivAt_inv hden.ne').comp v hbase
  rw [hderiv] at hinv
  simpa [Function.comp_def] using hinv

end DifferentialGeometry.Geometry
