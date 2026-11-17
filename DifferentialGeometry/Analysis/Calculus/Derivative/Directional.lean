module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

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
