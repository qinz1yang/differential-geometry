module

public import DifferentialGeometry.Analysis.LinearAlgebra.ComplexDeterminant
public import Mathlib.Analysis.InnerProductSpace.NormDet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex

namespace Complex

theorem det_fderiv_of_hasDerivAt {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d z) :
    (fderiv ℝ f z).det = normSq d := by
  have hF : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ)
      z := h.hasFDerivAt.restrictScalars ℝ
  rw [hF.fderiv, ContinuousLinearMap.det, DifferentialGeometry.Geometry.complex_linearMap_det]
  simp only [ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, one_mul, mul_re, mul_im, I_re, I_im, normSq_apply]
  ring

end Complex
