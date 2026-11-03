module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Integration.Measure.Estimates.ExponentialTail

@[expose] public section

noncomputable section

open MeasureTheory

namespace MeasureTheory

private theorem exp_centered_log_eq_rpow
    {r : ℝ} (hr : 0 < r) (p c : ℝ) :
    Real.exp (p * (Real.log r - c)) =
      Real.exp (-p * c) * r ^ p := by
  rw [mul_sub, Real.exp_sub]
  have hrpow : Real.exp (p * Real.log r) = r ^ p := by
    rw [Real.rpow_def_of_pos hr]
    congr 1
    ring
  rw [hrpow, div_eq_mul_inv, ← Real.exp_neg]
  have harg : -(p * c) = -p * c := by ring
  rw [harg]
  ring

private theorem exp_neg_centered_log_eq_rpow
    {r : ℝ} (hr : 0 < r) (p c : ℝ) :
    Real.exp (-p * (Real.log r - c)) =
      Real.exp (p * c) * r ^ (-p) := by
  simpa only [neg_mul, neg_neg] using exp_centered_log_eq_rpow hr (-p) c

theorem integral_rpow_mul_integral_rpow_neg_le_of_exponential_tails
    {X : Type*} [MeasurableSpace X]
    (muPlus muMinus : Measure X) [IsFiniteMeasure muPlus] [IsFiniteMeasure muMinus]
    (u : X → ℝ) (hpos : ∀ x, 0 < u x)
    {p c decay BPlus BMinus : ℝ}
    (hp : 0 < p) (hpdecay : p < decay)
    (hBPlus : 0 ≤ BPlus) (hBMinus : 0 ≤ BMinus)
    (hmeasPlus : AEMeasurable (fun x => Real.log (u x) - c) muPlus)
    (hmeasMinus : AEMeasurable (fun x => Real.log (u x) - c) muMinus)
    (htailPlus : ∀ level : ℝ, 0 < level →
      muPlus {x | level < Real.log (u x) - c} ≤
        ENNReal.ofReal (BPlus * Real.exp (-decay * level)))
    (htailMinus : ∀ level : ℝ, 0 < level →
      muMinus {x | level < -(Real.log (u x) - c)} ≤
        ENNReal.ofReal (BMinus * Real.exp (-decay * level))) :
    (∫ x, u x ^ p ∂muPlus) * (∫ x, u x ^ (-p) ∂muMinus) ≤
      (muPlus.real Set.univ + BPlus * p / (decay - p)) *
        (muMinus.real Set.univ + BMinus * p / (decay - p)) := by
  have hplus :=
    DifferentialGeometry.Analysis.Measure.integrable_exp_and_integral_le_of_exponential_tail
      muPlus (fun x => Real.log (u x) - c) hmeasPlus hp hpdecay hBPlus htailPlus
  have hminus :=
    DifferentialGeometry.Analysis.Measure.integrable_exp_and_integral_le_of_exponential_tail
      muMinus (fun x => -(Real.log (u x) - c)) hmeasMinus.neg
        hp hpdecay hBMinus htailMinus
  let Aplus : ℝ := muPlus.real Set.univ + BPlus * p / (decay - p)
  let Aminus : ℝ := muMinus.real Set.univ + BMinus * p / (decay - p)
  let Pplus : ℝ := ∫ x, u x ^ p ∂muPlus
  let Pminus : ℝ := ∫ x, u x ^ (-p) ∂muMinus
  have hAplus : 0 ≤ Aplus := by
    dsimp only [Aplus]
    exact add_nonneg ENNReal.toReal_nonneg
      (div_nonneg (mul_nonneg hBPlus hp.le) (sub_nonneg.mpr hpdecay.le))
  have hAminus : 0 ≤ Aminus := by
    dsimp only [Aminus]
    exact add_nonneg ENNReal.toReal_nonneg
      (div_nonneg (mul_nonneg hBMinus hp.le) (sub_nonneg.mpr hpdecay.le))
  have hplus_identity :
      (∫ x, Real.exp (p * (Real.log (u x) - c)) ∂muPlus) =
        Real.exp (-p * c) * Pplus := by
    calc
      (∫ x, Real.exp (p * (Real.log (u x) - c)) ∂muPlus) =
          ∫ x, Real.exp (-p * c) * u x ^ p ∂muPlus := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact exp_centered_log_eq_rpow (hpos x) p c
      _ = Real.exp (-p * c) * Pplus := integral_const_mul _ _
  have hminus_identity :
      (∫ x, Real.exp (-p * (Real.log (u x) - c)) ∂muMinus) =
        Real.exp (p * c) * Pminus := by
    calc
      (∫ x, Real.exp (-p * (Real.log (u x) - c)) ∂muMinus) =
          ∫ x, Real.exp (p * c) * u x ^ (-p) ∂muMinus := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact exp_neg_centered_log_eq_rpow (hpos x) p c
      _ = Real.exp (p * c) * Pminus := integral_const_mul _ _
  have hplus' : Real.exp (-p * c) * Pplus ≤ Aplus := by
    rw [← hplus_identity]
    exact hplus.2
  have hminus' : Real.exp (p * c) * Pminus ≤ Aminus := by
    rw [← hminus_identity]
    simpa only [mul_neg, neg_mul] using hminus.2
  have hPminus : 0 ≤ Pminus := by
    dsimp only [Pminus]
    exact integral_nonneg fun x => Real.rpow_nonneg (hpos x).le _
  have hleft_minus : 0 ≤ Real.exp (p * c) * Pminus :=
    mul_nonneg (Real.exp_pos _).le hPminus
  have hmul := mul_le_mul hplus' hminus' hleft_minus hAplus
  have hexp : Real.exp (-p * c) * Real.exp (p * c) = 1 := by
    rw [← Real.exp_add]
    have : -p * c + p * c = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    (∫ x, u x ^ p ∂muPlus) * (∫ x, u x ^ (-p) ∂muMinus) =
        (Real.exp (-p * c) * Real.exp (p * c)) *
          (Pplus * Pminus) := by
            rw [hexp, one_mul]
    _ = (Real.exp (-p * c) * Pplus) *
          (Real.exp (p * c) * Pminus) := by ring
    _ ≤ Aplus * Aminus := hmul
    _ = (muPlus.real Set.univ + BPlus * p / (decay - p)) *
        (muMinus.real Set.univ + BMinus * p / (decay - p)) := rfl

end MeasureTheory
