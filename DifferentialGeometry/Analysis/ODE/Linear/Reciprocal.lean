module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem eq_linear_scale_of_deriv_eq_neg_div
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn f (Iic (0 : ℝ)))
    (hderiv : ∀ s : ℝ, s < 0 → HasDerivAt f (-f s / (T - s)) s)
    {t : ℝ} (ht : t ≤ 0) :
    f t = ((T - t) / T) * f 0 := by
  let F : ℝ → ℝ := fun s => f s / (T - s)
  have hden (s : ℝ) (hs : s ≤ 0) : T - s ≠ 0 := ne_of_gt (by linarith)
  have hFcont : ContinuousOn F (Iic (0 : ℝ)) :=
    hcont.div (continuous_const.sub continuous_id).continuousOn hden
  have hFderiv (s : ℝ) (hs : s < 0) : HasDerivAt F 0 s := by
    have hd : HasDerivAt (fun r : ℝ => T - r) (-1) s :=
      (hasDerivAt_id s).const_sub T
    have hquot := (hderiv s hs).fun_div hd (hden s hs.le)
    have hcoeff : ((-f s / (T - s)) * (T - s) - f s * (-1)) /
        (T - s) ^ 2 = 0 := by
      rw [div_mul_cancel₀ _ (hden s hs.le)]
      simp
    rw [hcoeff] at hquot
    exact hquot
  have hFdiff : DifferentiableOn ℝ F (interior (Iic (0 : ℝ))) := by
    intro s hs
    rw [interior_Iic] at hs
    exact (hFderiv s hs).differentiableAt.differentiableWithinAt
  have hFzero : ∀ s ∈ interior (Iic (0 : ℝ)), deriv F s = 0 := by
    intro s hs
    rw [interior_Iic] at hs
    exact (hFderiv s hs).deriv
  have hmono : MonotoneOn F (Iic (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0) hFcont hFdiff
      (fun s hs => by rw [hFzero s hs])
  have hanti : AntitoneOn F (Iic (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0) hFcont hFdiff
      (fun s hs => by rw [hFzero s hs])
  have hratio : f t / (T - t) = f 0 / T := by
    have heq : F t = F 0 :=
      le_antisymm (hmono ht (by simp) ht) (hanti ht (by simp) ht)
    simpa only [F, sub_zero] using heq
  calc
    f t = (f t / (T - t)) * (T - t) := (div_mul_cancel₀ _ (hden t ht)).symm
    _ = (f 0 / T) * (T - t) := by rw [hratio]
    _ = ((T - t) / T) * f 0 := by ring

end DifferentialGeometry.Analysis.ODE
