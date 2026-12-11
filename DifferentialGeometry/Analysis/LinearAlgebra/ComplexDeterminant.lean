module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem fderiv_apply_one_of_hasDerivAt {F : ℂ → ℂ} {z Dx : ℂ} (hF : DifferentiableAt ℝ F z)
    (h : HasDerivAt (fun t : ℝ => F (z + t)) Dx 0) : fderiv ℝ F z 1 = Dx := by
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z)
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + ((0 : ℝ) : ℂ)) := by simpa using hF.hasFDerivAt
  have hc := hF'.comp_hasDerivAt (0 : ℝ) hl
  simpa using hc.unique h

theorem fderiv_apply_I_of_hasDerivAt {F : ℂ → ℂ} {z Dy : ℂ} (hF : DifferentiableAt ℝ F z)
    (h : HasDerivAt (fun t : ℝ => F (z + t * Complex.I)) Dy 0) :
    fderiv ℝ F z Complex.I = Dy := by
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add z)
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + ((0 : ℝ) : ℂ) * Complex.I) := by
    simpa using hF.hasFDerivAt
  have hc := hF'.comp_hasDerivAt (0 : ℝ) hl
  simpa using hc.unique h

end DifferentialGeometry.Analysis
end
end

open Complex

namespace DifferentialGeometry.Analysis.LinearAlgebra

theorem complex_linearMap_det (A : ℂ →ₗ[ℝ] ℂ) :
    A.det = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem det_neg_conj_clm :
    LinearMap.det ((-(conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := by
  rw [complex_linearMap_det]
  simp

theorem injective_of_det_ne_zero {f : ℂ →L[ℝ] ℂ} (h : f.det ≠ 0) : Function.Injective f := by
  have hu : IsUnit (f : ℂ →ₗ[ℝ] ℂ) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  exact LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 hu)

theorem injective_of_det_pos {f : ℂ →L[ℝ] ℂ} (h : 0 < f.det) : Function.Injective f :=
  injective_of_det_ne_zero h.ne'

theorem complex_fderiv_det_eq_of_partials {F : ℂ → ℂ} {z Dx Dy : ℂ}
    (hF : DifferentiableAt ℝ F z)
    (hx : HasDerivAt (fun t : ℝ => F (z + t)) Dx 0)
    (hy : HasDerivAt (fun t : ℝ => F (z + t * Complex.I)) Dy 0) :
    (fderiv ℝ F z).det = Dx.re * Dy.im - Dy.re * Dx.im := by
  rw [ContinuousLinearMap.det, complex_linearMap_det]
  change (fderiv ℝ F z 1).re * (fderiv ℝ F z Complex.I).im -
    (fderiv ℝ F z Complex.I).re * (fderiv ℝ F z 1).im = _
  rw [DifferentialGeometry.Analysis.fderiv_apply_one_of_hasDerivAt hF hx,
    DifferentialGeometry.Analysis.fderiv_apply_I_of_hasDerivAt hF hy]

end DifferentialGeometry.Analysis.LinearAlgebra

section

set_option autoImplicit false

namespace LinearMap

end LinearMap

end
