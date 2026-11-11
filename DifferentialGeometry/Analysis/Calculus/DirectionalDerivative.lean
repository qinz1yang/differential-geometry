module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem fderiv_apply_one_one_of_add_diag {f : ℝ × ℝ → ℝ} {v : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f v) (hdiag : ∀ t : ℝ, f (v + (t, t)) = f v + t) :
    fderiv ℝ f v (1, 1) = 1 := by
  have hline : HasDerivAt (fun t : ℝ => v + t • ((1 : ℝ), (1 : ℝ))) ((1 : ℝ), (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (1 : ℝ))).const_add v
  have hcomp : HasDerivAt (fun t : ℝ => f (v + t • ((1 : ℝ), (1 : ℝ)))) (fderiv ℝ f v (1, 1)) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • ((1 : ℝ), (1 : ℝ))) := by
      simpa using hf.hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hline
  have hfun : (fun t : ℝ => f (v + t • ((1 : ℝ), (1 : ℝ)))) = fun t => f v + t := by
    funext t
    have ht : t • ((1 : ℝ), (1 : ℝ)) = (t, t) := by simp
    rw [ht, hdiag]
  rw [hfun] at hcomp
  exact hcomp.unique ((hasDerivAt_id (0 : ℝ)).const_add (f v))

end DifferentialGeometry.Analysis
