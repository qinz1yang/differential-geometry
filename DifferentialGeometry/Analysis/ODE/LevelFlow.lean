module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem f_flow_eq_sub_of_fderiv_eq_neg_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {X : E → E} (hf : ContDiff ℝ 1 f)
    (_hX : ContDiff ℝ 1 X) (h : ∀ x, fderiv ℝ f x (X x) = -1)
    {Φ : ℝ → E → E} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) :
    ∀ t x, f (Φ t x) = f x - t := by
  intro t x
  let g : ℝ → ℝ := fun s => f (Φ s x) + s
  have hgderiv : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hf' : HasFDerivAt f (fderiv ℝ f (Φ s x)) (Φ s x) :=
      ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hcomp : HasDerivAt (fun s => f (Φ s x))
        (fderiv ℝ f (Φ s x) (X (Φ s x))) s :=
      hf'.comp_hasDerivAt s (hΦ s x)
    have hsum : HasDerivAt (fun s => f (Φ s x) + s)
        (fderiv ℝ f (Φ s x) (X (Φ s x)) + 1) s :=
      hcomp.add (hasDerivAt_id s)
    rw [h (Φ s x)] at hsum
    simpa using hsum
  have hgdiff : Differentiable ℝ g := fun s => (hgderiv s).differentiableAt
  have hconst : ∀ s, g s = g 0 := fun s =>
    is_const_of_deriv_eq_zero hgdiff (fun s => (hgderiv s).deriv) s 0
  have hs := hconst t
  dsimp [g] at hs
  rw [hΦ0 x] at hs
  linarith

end DifferentialGeometry.Analysis
