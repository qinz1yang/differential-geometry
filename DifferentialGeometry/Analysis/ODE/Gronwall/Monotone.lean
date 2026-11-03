module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem antitoneOn_exp_mul_of_deriv_le_on
    {f f' : Real → Real} {K : Real} {J : Set Real}
    (hJ : Convex Real J)
    (hcont : ContinuousOn f J)
    (hderiv : ∀ t ∈ interior J, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ interior J, f' t ≤ K * f t) :
    AntitoneOn (fun t => Real.exp (-K * t) * f t) J := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos hJ
  · exact ContinuousOn.mul
      (Real.continuous_exp.comp_continuousOn
        ((continuous_const.mul continuous_id).continuousOn)) hcont
  · intro t ht
    have hw : HasDerivAt (fun s : Real => Real.exp (-K * s))
        (Real.exp (-K * t) * (-K)) t := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id t).const_mul (-K)).exp
    exact (hw.mul (hderiv t ht)).hasDerivWithinAt
  · intro t ht
    have hw : HasDerivAt (fun s : Real => Real.exp (-K * s))
        (Real.exp (-K * t) * (-K)) t := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id t).const_mul (-K)).exp
    have hinside : -K * f t + f' t ≤ 0 := by
      linarith [hle t ht]
    have hmul := mul_le_mul_of_nonneg_left hinside
      (Real.exp_pos (-K * t)).le
    calc
      Real.exp (-K * t) * (-K) * f t + Real.exp (-K * t) * f' t =
          Real.exp (-K * t) * (-K * f t + f' t) := by ring
      _ ≤ Real.exp (-K * t) * 0 := hmul
      _ = 0 := mul_zero _

theorem antitoneOn_exp_mul_of_deriv_le
    {f f' : Real → Real} {a b K : Real}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ K * f t) :
    AntitoneOn (fun t => Real.exp (-K * t) * f t) (Icc a b) := by
  apply antitoneOn_exp_mul_of_deriv_le_on (J := Icc a b) (convex_Icc a b) hcont
  · intro t ht
    exact hderiv t (by simpa only [interior_Icc] using ht)
  · intro t ht
    exact hle t (by simpa only [interior_Icc] using ht)

end DifferentialGeometry.Analysis.ODE
