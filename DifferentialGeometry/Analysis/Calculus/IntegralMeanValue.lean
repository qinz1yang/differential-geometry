module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

open MeasureTheory Set
open scoped ENNReal

theorem abs_sub_le_of_abs_deriv_le_mul_of_lintegral_le
    {f fp v : ℝ → ℝ} {a b c d K B : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc c d) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hderiv : ∀ w ∈ Set.Icc a b, HasDerivAt f (fp w) w)
    (hbd : ∀ w ∈ Set.Icc a b, |fp w| ≤ K * v w)
    (hint : (∫⁻ w in Set.Icc c d, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B) :
    |f b - f a| ≤ K * B := by
  have hderiv' : ∀ w ∈ Set.uIcc a b, HasDerivAt f (deriv f w) w := by
    intro w hw
    rw [Set.uIcc_of_le hab] at hw
    have h := hderiv w hw
    rw [h.deriv]
    exact h
  have hbd' : ∀ w ∈ Set.Icc a b, |deriv f w| ≤ K * v w := by
    intro w hw
    rw [(hderiv w hw).deriv]
    exact hbd w hw
  have hmono : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ) ≤
      ENNReal.ofReal K * ENNReal.ofReal B := by
    have h1 : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ) ≤
        ∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w) := by
      refine lintegral_mono_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with w hw
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hbd' w (Set.Ioc_subset_Icc_self hw))
    have h2 : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w)) =
        ENNReal.ofReal K * ∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h3 : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B :=
      le_trans (lintegral_mono_set (Set.Ioc_subset_Icc_self.trans hsub)) hint
    calc (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ)
        ≤ ∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w) := h1
      _ = ENNReal.ofReal K * ∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w) := h2
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := mul_le_mul' le_rfl h3
  have hfin : HasFiniteIntegral (deriv f) (volume.restrict (Set.Ioc a b)) := by
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hintg : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ⟨(stronglyMeasurable_deriv f).aestronglyMeasurable, hfin⟩
  have hFTC : ∫ w in a..b, deriv f w = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hintg
  have hnorm : ‖f b - f a‖ ≤
      (∫⁻ w in Set.Ioc a b, ENNReal.ofReal ‖deriv f w‖).toReal := by
    rw [← hFTC, intervalIntegral.integral_of_le hab]
    exact norm_integral_le_lintegral_norm _
  have heq : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal ‖deriv f w‖) =
      ∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ := by
    refine lintegral_congr fun w => ?_
    rw [ofReal_norm]
  rw [heq] at hnorm
  have htoReal : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ).toReal ≤ K * B := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne hmono
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hB] at h
  rw [Real.norm_eq_abs] at hnorm
  linarith

end DifferentialGeometry.Analysis
