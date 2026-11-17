module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace DifferentialGeometry

theorem hasDerivWithinAt_mul_of_eq_zero {f A : ℝ → ℝ} {A' : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : ContinuousWithinAt f s t) (hA : HasDerivWithinAt A A' s t) (hA0 : A t = 0) :
    HasDerivWithinAt (fun r : ℝ => f r * A r) (f t * A') s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hA ⊢
  have hslope : ∀ r : ℝ,
      slope (fun y : ℝ => f y * A y) t r = f r * slope A t r := by
    intro r
    simp only [slope_def_field, hA0]
    ring
  refine Filter.Tendsto.congr (fun r => (hslope r).symm) ?_
  exact Filter.Tendsto.mul (hf.mono Set.sdiff_subset) hA

end DifferentialGeometry

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_comp_prodMk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E × ℝ → ℝ} (hh : Differentiable ℝ h) (p : E) (x : ℝ) :
    HasDerivAt (fun y => h (p, y)) (fderiv ℝ h (p, x) (0, 1)) x :=
  (hh (p, x)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x p).prodMk (hasDerivAt_id x))

end DifferentialGeometry.Analysis
