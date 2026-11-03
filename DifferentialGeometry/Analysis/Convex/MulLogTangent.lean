module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

open Set

theorem mul_log_add_mul_le_tangent (b a y : ℝ) (hy : 0 ≤ y) :
    a * y - Real.exp (a - b - 1) ≤ y * (Real.log y + b) := by
  rcases eq_or_lt_of_le hy with h0 | hypos
  · subst y
    have hexp : 0 < Real.exp (a - b - 1) := Real.exp_pos _
    simp only [mul_zero, Real.log_zero, zero_add, mul_zero]
    linarith
  · let z : ℝ := Real.exp (a - b - 1) / y
    have hzpos : 0 < z := div_pos (Real.exp_pos _) hypos
    have hlog : Real.log z = a - b - 1 - Real.log y := by
      dsimp [z]
      rw [Real.log_div (Real.exp_pos _).ne' hypos.ne', Real.log_exp]
    have hz : Real.log z + 1 ≤ z := by
      linarith [Real.log_le_sub_one_of_pos hzpos]
    have harg : Real.log y + b = a - 1 - Real.log z := by
      rw [hlog]
      ring
    have hkey : a - Real.exp (a - b - 1) / y ≤ Real.log y + b := by
      have hz' : a - z ≤ a - 1 - Real.log z := by linarith
      dsimp [z] at hz'
      rw [harg]
      exact hz'
    have hmul := mul_le_mul_of_nonneg_right hkey hypos.le
    have hleft : (a - Real.exp (a - b - 1) / y) * y =
        a * y - Real.exp (a - b - 1) := by
      field_simp [hypos.ne']
    have hmul' : a * y - Real.exp (a - b - 1) ≤ (Real.log y + b) * y := by
      rwa [hleft] at hmul
    simpa [mul_comm] using hmul'

theorem mul_log_add_mul_eq_tangent (b a : ℝ) :
    a * Real.exp (a - b - 1) - Real.exp (a - b - 1) =
      Real.exp (a - b - 1) * (Real.log (Real.exp (a - b - 1)) + b) := by
  rw [Real.log_exp]
  ring

theorem strictMonoOn_mul_log_add_mul (b : ℝ) :
    StrictMonoOn (fun x : ℝ => x * (Real.log x + b))
      (Set.Ici (Real.exp (-b - 1))) := by
  let f : ℝ → ℝ := fun x => x * (Real.log x + b)
  have hcont : ContinuousOn f (Set.Ici (Real.exp (-b - 1))) := by
    have hlog : Continuous (fun y : ℝ => y * Real.log y) := Real.continuous_mul_log
    have hlin : Continuous (fun y : ℝ => y * b) := continuous_id.mul continuous_const
    have hsum : Continuous (fun y : ℝ => y * Real.log y + y * b) := hlog.add hlin
    have h : Continuous f := by
      convert hsum using 1
      ext y
      simp only [f]
      ring
    exact h.continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont ?_
  intro x hx
  have hx' : Real.exp (-b - 1) < x := by simpa using hx
  have hxpos : 0 < x := lt_trans (Real.exp_pos _) hx'
  have hderiv : HasDerivAt f (Real.log x + b + 1) x := by
    dsimp [f]
    have h1 : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log x + 1) x :=
      Real.hasDerivAt_mul_log hxpos.ne'
    have h2 : HasDerivAt (fun y : ℝ => y * b) b x := by
      simpa using (hasDerivAt_id x).mul_const b
    have h3 : HasDerivAt (fun y : ℝ => y * Real.log y + y * b)
        (Real.log x + 1 + b) x := h1.add h2
    simpa [f, mul_add, add_comm, add_left_comm, add_assoc] using h3
  rw [hderiv.deriv]
  have hlog : Real.log (Real.exp (-b - 1)) < Real.log x :=
    (Real.log_lt_log_iff (Real.exp_pos _) hxpos).mpr hx'
  rw [Real.log_exp] at hlog
  linarith

theorem strictAntiOn_mul_log_add_mul (b : ℝ) :
    StrictAntiOn (fun x : ℝ => x * (Real.log x + b))
      (Set.Ioc 0 (Real.exp (-b - 1))) := by
  let f : ℝ → ℝ := fun x => x * (Real.log x + b)
  have hcont : ContinuousOn f (Set.Ioc 0 (Real.exp (-b - 1))) := by
    have hlog : Continuous (fun y : ℝ => y * Real.log y) := Real.continuous_mul_log
    have hlin : Continuous (fun y : ℝ => y * b) := continuous_id.mul continuous_const
    have hsum : Continuous (fun y : ℝ => y * Real.log y + y * b) := hlog.add hlin
    have h : Continuous f := by
      convert hsum using 1
      ext y
      simp only [f]
      ring
    exact h.continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) hcont ?_
  intro x hx
  rw [interior_Ioc] at hx
  have hxpos : 0 < x := hx.1
  have hx' : x < Real.exp (-b - 1) := hx.2
  have hderiv : HasDerivAt f (Real.log x + b + 1) x := by
    dsimp [f]
    have h1 : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log x + 1) x :=
      Real.hasDerivAt_mul_log hxpos.ne'
    have h2 : HasDerivAt (fun y : ℝ => y * b) b x := by
      simpa using (hasDerivAt_id x).mul_const b
    have h3 : HasDerivAt (fun y : ℝ => y * Real.log y + y * b)
        (Real.log x + 1 + b) x := h1.add h2
    simpa [f, mul_add, add_comm, add_left_comm, add_assoc] using h3
  rw [hderiv.deriv]
  have hlog : Real.log x < Real.log (Real.exp (-b - 1)) :=
    (Real.log_lt_log_iff hxpos (Real.exp_pos _)).mpr hx'
  rw [Real.log_exp] at hlog
  linarith

end DifferentialGeometry.Analysis.Convex

end
