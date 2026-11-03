module

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem nestedOn_of_norm_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → E} {r r' : ℝ → ℝ} {c' : ℝ → E} {a b ε : ℝ}
    (hε : 0 < ε) (hc : ∀ x ∈ Icc a b, HasDerivAt c (c' x) x)
    (hr : ∀ x ∈ Icc a b, HasDerivAt r (r' x) x)
    (hb : ∀ x ∈ Icc a b, ‖c' x‖ ≤ -r' x - ε) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ‖c y - c x‖ < r x - r y := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => c s - c x) (f' := c') (a := x) (b := y)
    (B := fun s => r x - r s - ε * (s - x)) (B' := fun s => -r' s - ε)
    (fun s hs => ((hc s (hsub hs)).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun s hs => ((hc s (hsub (Ico_subset_Icc_self hs))).sub_const (c x)).hasDerivWithinAt)
    (by simp)
    (fun s hs => ((continuousAt_const.sub (hr s (hsub hs)).continuousAt).sub
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt)
    (fun s hs => by
      have h1 := ((hr s (hsub (Ico_subset_Icc_self hs))).const_sub (r x)).sub
        (((hasDerivAt_id s).sub_const x).const_mul ε)
      convert h1.hasDerivWithinAt using 1
      · exact funext fun z => rfl
      · ring)
    (fun s hs => hb s (hsub (Ico_subset_Icc_self hs)))
    (right_mem_Icc.mpr hxy.le)
  nlinarith

end DifferentialGeometry.Analysis
