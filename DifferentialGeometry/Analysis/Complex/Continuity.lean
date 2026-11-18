module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Complex

theorem contDiffAt_re_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun u => (f u).re) z := reCLM.contDiff.contDiffAt.comp z hf

theorem contDiffAt_im_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun u => (f u).im) z := imCLM.contDiff.contDiffAt.comp z hf

theorem contDiff_const_mul (c : ℂ) : ContDiff ℝ ∞ (fun z : ℂ => c * z) :=
  contDiff_const.mul contDiff_id

theorem contDiff_re : ContDiff ℝ ∞ (fun z : ℂ => z.re) := reCLM.contDiff

theorem contDiff_im : ContDiff ℝ ∞ (fun z : ℂ => z.im) := imCLM.contDiff

end Complex
