module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_mul_comp_sq {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (r : ℝ) :
    HasDerivAt (fun r : ℝ => r * P (r ^ 2)) (P (r ^ 2) + 2 * r ^ 2 * deriv P (r ^ 2)) r := by
  have hd : HasDerivAt P (deriv P (r ^ 2)) (r ^ 2) := ((hP.differentiable (by simp)) _).hasDerivAt
  have h2 : HasDerivAt (fun r : ℝ => P (r ^ 2)) (deriv P (r ^ 2) * (2 * r)) r := by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact HasDerivAt.comp (h := fun r : ℝ => r ^ 2) r hd hsq
  have h3 := (hasDerivAt_id' r).mul h2
  convert h3 using 1
  ring

theorem deriv_mul_comp_sq {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (r : ℝ) :
    deriv (fun r : ℝ => r * P (r ^ 2)) r = P (r ^ 2) + 2 * r ^ 2 * deriv P (r ^ 2) :=
  (hasDerivAt_mul_comp_sq hP r).deriv

end DifferentialGeometry.Analysis
