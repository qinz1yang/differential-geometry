module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem antitoneOn_mul_rpow_neg_of_deriv_le {V : ℝ → ℝ} {J : Set ℝ} {c : ℝ}
    (hJ : Convex ℝ J)
    (hcont : ContinuousOn V J)
    (hpos : ∀ t ∈ J, 0 < t + c)
    (hderiv : ∀ t ∈ interior J, HasDerivAt V (deriv V t) t)
    (hineq : ∀ t ∈ interior J, deriv V t ≤ 3 * V t / (2 * (t + c))) :
    AntitoneOn (fun t => V t * (t + c) ^ (-(3 / 2 : ℝ))) J := by
  have hcont' : ContinuousOn (fun t => V t * (t + c) ^ (-(3 / 2 : ℝ))) J :=
    hcont.mul (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
      (fun t ht => Or.inl (hpos t ht).ne'))
  have hderiv' : ∀ t ∈ interior J,
      HasDerivAt (fun s => V s * (s + c) ^ (-(3 / 2 : ℝ)))
        (deriv V t * (t + c) ^ (-(3 / 2 : ℝ)) +
          V t * ((-(3 / 2 : ℝ)) * (t + c) ^ (-(3 / 2 : ℝ) - 1))) t := by
    intro t ht
    have hp : 0 < t + c := hpos t (interior_subset ht)
    have hr : HasDerivAt (fun s => (s + c) ^ (-(3 / 2 : ℝ)))
        ((-(3 / 2 : ℝ)) * (t + c) ^ (-(3 / 2 : ℝ) - 1)) t := by
      simpa using ((hasDerivAt_id t).add_const c).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hp.ne')
    exact (hderiv t ht).mul hr
  refine antitoneOn_of_deriv_nonpos hJ hcont' ?_ ?_
  · intro t ht
    exact (hderiv' t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hderiv' t ht).deriv]
    have hp : 0 < t + c := hpos t (interior_subset ht)
    have hq : 0 < (t + c) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hp _
    have hsplit : (t + c) ^ (-(3 / 2 : ℝ) - 1) =
        (t + c) ^ (-(3 / 2 : ℝ)) / (t + c) := by
      rw [Real.rpow_sub hp, Real.rpow_one]
    rw [hsplit]
    have hle := mul_le_mul_of_nonneg_right (hineq t ht) hq.le
    have hzero : 3 * V t / (2 * (t + c)) * (t + c) ^ (-(3 / 2 : ℝ)) +
        V t * (-(3 / 2 : ℝ) * ((t + c) ^ (-(3 / 2 : ℝ)) / (t + c))) = 0 := by
      field_simp
      ring
    nlinarith

end DifferentialGeometry.Analysis.ODE
