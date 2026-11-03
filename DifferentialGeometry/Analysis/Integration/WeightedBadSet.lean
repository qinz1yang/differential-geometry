module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open Set MeasureTheory Filter intervalIntegral

namespace DifferentialGeometry.Analysis

theorem integral_weighted_add_indicator_le {F : ℝ → ℝ} {a b R error K mu : ℝ}
    {bad : Set ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hF0 : ∀ x ∈ Icc a b, 0 ≤ F x) (hFR : ∀ x ∈ Icc a b, F x ≤ R)
    (hR : 0 ≤ R) (he : 0 ≤ error) (hK : 0 ≤ K) (hmu : 0 ≤ mu)
    (hbad : MeasurableSet bad) (hsub : bad ⊆ Icc a b)
    (hm : volume bad ≤ ENNReal.ofReal mu) :
    IntegrableOn (fun x => error * F x + bad.indicator (fun y => K * F y) x) (Icc a b) ∧
    (∫ x in a..b, error * F x + bad.indicator (fun y => K * F y) x) ≤
      R * (error * (b - a) + K * mu) := by
  have hFi : IntegrableOn F (Icc a b) := hF.integrableOn_Icc
  have hei := hFi.const_mul error
  have hKi := (hFi.const_mul K).indicator hbad
  have heint : IntervalIntegrable (fun x => error * F x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hei
  have hKint : IntervalIntegrable (bad.indicator (fun x => K * F x)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hKi
  refine ⟨hei.add hKi, ?_⟩
  have hbase : (∫ x in a..b, error * F x) ≤ error * R * (b - a) := by
    have hc : IntervalIntegrable (fun _ : ℝ => error * R) volume a b :=
      continuous_const.intervalIntegrable a b
    have hh := intervalIntegral.integral_mono_on hab heint hc
      (fun x hx => mul_le_mul_of_nonneg_left (hFR x hx) he)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] using hh
  have hfinite : volume bad < ⊤ := hm.trans_lt ENNReal.ofReal_lt_top
  have hnorm : ‖∫ x in bad, K * F x‖ ≤ K * R * volume.real bad :=
    norm_setIntegral_le_of_norm_le_const hfinite (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (hF0 x (hsub hx)))]
      exact mul_le_mul_of_nonneg_left (hFR x (hsub hx)) hK)
  have hreal : volume.real bad ≤ mu := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hmu)
  have hbadIntegral : (∫ x in a..b, bad.indicator (fun y => K * F y) x) =
      ∫ x in bad, K * F x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator hbad, inter_eq_right.mpr hsub]
  rw [intervalIntegral.integral_add heint hKint, hbadIntegral]
  have habsnorm : |∫ x in bad, K * F x| ≤ K * R * volume.real bad := by
    simpa only [Real.norm_eq_abs] using hnorm
  have hcost : (∫ x in bad, K * F x) ≤ K * R * mu :=
    (le_abs_self _).trans (habsnorm.trans
      (mul_le_mul_of_nonneg_left hreal (mul_nonneg hK hR)))
  nlinarith

end DifferentialGeometry.Analysis
