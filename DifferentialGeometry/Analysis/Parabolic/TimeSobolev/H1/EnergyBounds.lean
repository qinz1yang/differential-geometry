module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set intervalIntegral

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace Real X]

theorem norm_le_sqrt_of_integral_inner_le
    {T A0 B c : Real} (hT : 0 ≤ T) (hA : 0 ≤ A0) (hc : 0 < c)
    (u : timeH1 X T) (A : Real → X →L[Real] X)
    (hcoer : ∀ᵐ t ∂timeMeasure T, ∀ v, c * ‖v‖ ^ 2 ≤ inner Real (A t v) v)
    (hint : Integrable (fun t => inner Real (A t (u.deriv t)) (u.deriv t))
      (timeMeasure T))
    (hinit : ‖u.initial‖ ≤ A0)
    (henergy : (∫ t in (0)..T,
      (1 / 2 : Real) * inner Real (A t (u.deriv t)) (u.deriv t)) ≤ B) :
    ‖u‖ ≤ Real.sqrt (A0 ^ 2 + B / (c / 2)) := by
  have hnormInt : IntervalIntegrable (fun s => ‖u.deriv s‖ ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    change Integrable (fun s => ‖u.deriv s‖ ^ 2) (timeMeasure T)
    simpa only [real_inner_self_eq_norm_sq] using
      (MeasureTheory.L2.integrable_inner (𝕜 := Real) u.deriv u.deriv)
  have hkinInt : IntervalIntegrable
      (fun s => (1 / 2 : Real) * inner Real (A s (u.deriv s)) (u.deriv s))
      volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    change Integrable
      (fun s => (1 / 2 : Real) * inner Real (A s (u.deriv s)) (u.deriv s))
      (timeMeasure T)
    exact hint.const_mul (1 / 2 : Real)
  have hcoer' : ∀ᵐ s ∂volume.restrict (Icc (0 : Real) T),
      ∀ v, c * ‖v‖ ^ 2 ≤ inner Real (A s v) v := by
    simpa only [timeMeasure] using hcoer
  have hmono : (∫ s in (0)..T, (c / 2) * ‖u.deriv s‖ ^ 2) ≤
      ∫ s in (0)..T,
        (1 / 2 : Real) * inner Real (A s (u.deriv s)) (u.deriv s) := by
    refine intervalIntegral.integral_mono_ae_restrict hT
      (hnormInt.const_mul (c / 2)) hkinInt ?_
    filter_upwards [hcoer'] with s hs
    calc
      (c / 2) * ‖u.deriv s‖ ^ 2 =
          (1 / 2 : Real) * (c * ‖u.deriv s‖ ^ 2) := by ring
      _ ≤ (1 / 2 : Real) * inner Real (A s (u.deriv s)) (u.deriv s) :=
        mul_le_mul_of_nonneg_left (hs (u.deriv s)) (by norm_num)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hnormEq :
      (∫ s in (0)..T, ‖u.deriv s‖ ^ 2) = ‖u.deriv‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← norm_sq_eq_integral]
  rw [hnormEq] at hmono
  have hderiv : (c / 2) * ‖u.deriv‖ ^ 2 ≤ B := hmono.trans henergy
  have hderiv' : ‖u.deriv‖ ^ 2 ≤ B / (c / 2) :=
    (le_div_iff₀' (by positivity : 0 < c / 2)).2 hderiv
  have hinitSq : ‖u.initial‖ ^ 2 ≤ A0 ^ 2 := by
    nlinarith [hinit, norm_nonneg u.initial]
  have hsq : ‖u‖ ^ 2 ≤ A0 ^ 2 + B / (c / 2) := by
    rw [norm_sq_eq]
    exact add_le_add hinitSq hderiv'
  have hrad : 0 ≤ A0 ^ 2 + B / (c / 2) :=
    (sq_nonneg ‖u‖).trans hsq
  nlinarith [Real.sq_sqrt hrad, Real.sqrt_nonneg (A0 ^ 2 + B / (c / 2)),
    norm_nonneg u, hA]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1
