module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Complex

theorem HasDerivAt.normSq {γ : ℝ → ℂ} {V : ℂ} {t : ℝ} (hγ : HasDerivAt γ V t) :
    HasDerivAt (fun s => Complex.normSq (γ s))
      (2 * ((γ t).re * V.re + (γ t).im * V.im)) t := by
  have hre : HasDerivAt (fun s => (γ s).re) V.re t := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
    simp
  have him : HasDerivAt (fun s => (γ s).im) V.im t := by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
    simp
  have e : (fun s => Complex.normSq (γ s)) =
      fun s => ((γ s).re) ^ 2 + ((γ s).im) ^ 2 := by
    funext s
    simp [Complex.normSq_apply]
    ring
  rw [e]
  refine (((hre.pow 2).add (him.pow 2))).congr_deriv ?_
  simp
  ring

namespace Complex

theorem re_sq_eq (u : ℂ) : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by
  simp only [sq, Complex.mul_re]

theorem abs_re_sq_div_normSq_le (u : ℂ) : |(u ^ 2).re / normSq u| ≤ 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hs : 0 < normSq u := normSq_pos.mpr hu
  rw [abs_div, abs_of_pos hs, div_le_one hs, re_sq_eq, normSq_apply, abs_le]
  constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im]

end Complex

end
