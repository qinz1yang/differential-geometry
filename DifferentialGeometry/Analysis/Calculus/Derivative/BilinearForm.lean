module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivWithinAt_bilinear_apply
    {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {a b : ℝ → E} {S : Set ℝ} {t : ℝ}
    {B' : E →L[ℝ] E →L[ℝ] ℝ} {a' b' : E}
    (hB : HasDerivWithinAt B B' S t) (ha : HasDerivWithinAt a a' S t)
    (hb : HasDerivWithinAt b b' S t) :
    HasDerivWithinAt (fun s : ℝ => B s (a s) (b s))
      (B' (a t) (b t) + B t a' (b t) + B t (a t) b') S t := by
  have step1 := hB.clm_apply ha
  have step2 := step1.clm_apply hb
  simpa only [add_apply] using step2

theorem hasDerivAt_bilinear_apply
    {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {a b : ℝ → E} {t : ℝ}
    {B' : E →L[ℝ] E →L[ℝ] ℝ} {a' b' : E}
    (hB : HasDerivAt B B' t) (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s : ℝ => B s (a s) (b s))
      (B' (a t) (b t) + B t a' (b t) + B t (a t) b') t := by
  have step1 := hB.clm_apply ha
  have step2 := step1.clm_apply hb
  simpa only [add_apply] using step2

end DifferentialGeometry
