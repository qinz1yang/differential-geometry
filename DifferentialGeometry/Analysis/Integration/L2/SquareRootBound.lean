import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open MeasureTheory
open scoped ENNReal

private lemma sq_eLpNorm_two_eq_lintegral_enorm_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ) ^ 2 = ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
  classical
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) h2_ne_zero h2_ne_top hf]
  have h2_toReal : ((2 : ℝ≥0∞)).toReal = 2 := by show ENNReal.toReal 2 = 2; rfl
  rw [h2_toReal]
  have h_inner_eq : ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂μ =
      ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards with x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
  rw [h_inner_eq, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

private lemma le_sqrt_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) :
    x ≤ y ^ ((1 : ℝ) / 2) := by
  have h_xpow : x = (x ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← ENNReal.rpow_natCast x 2, ← ENNReal.rpow_mul]
    norm_num
  conv_lhs => rw [h_xpow]
  exact ENNReal.rpow_le_rpow h (by norm_num)

private lemma sqrt_ofReal_eq_ofReal_sqrt {S : ℝ} (hS : 0 ≤ S) :
    (ENNReal.ofReal S) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt S) := by
  rw [show S = Real.sqrt S * Real.sqrt S from (Real.mul_self_sqrt hS).symm,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    show (ENNReal.ofReal (Real.sqrt S)) * (ENNReal.ofReal (Real.sqrt S)) =
      (ENNReal.ofReal (Real.sqrt S)) ^ 2 from by ring,
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

private lemma eLpNorm_two_le_ofReal_sqrt
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {S : ℝ} (hS : 0 ≤ S)
    (h_sq : (eLpNorm f 2 μ) ^ 2 ≤ ENNReal.ofReal S) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt S) := by
  have h_pow := le_sqrt_of_sq_le h_sq
  rw [sqrt_ofReal_eq_ofReal_sqrt hS] at h_pow
  exact h_pow

theorem eLpNorm_two_le_sqrt_mul_of_sq_le_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f q : α → ℝ} {C N : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hf : AEStronglyMeasurable f μ)
    (hq : Integrable q μ) (hq_nn : ∀ x, 0 ≤ q x)
    (hpt : ∀ x, f x ^ 2 ≤ C * q x) (hint : ∫ x, q x ∂μ ≤ N ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal N := by
  have hpt_enn : ∀ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (C * q x) := by
    intro x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    exact ENNReal.ofReal_le_ofReal (hpt x)
  have hsq : (eLpNorm f 2 μ) ^ 2 ≤ ENNReal.ofReal (C * N ^ 2) := by
    rw [sq_eLpNorm_two_eq_lintegral_enorm_sq μ f hf]
    calc
      ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (C * q x) ∂μ := lintegral_mono hpt_enn
      _ = ENNReal.ofReal (∫ x, C * q x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hq.const_mul C)
          (Filter.Eventually.of_forall fun x => mul_nonneg hC (hq_nn x))).symm
      _ = ENNReal.ofReal (C * ∫ x, q x ∂μ) := by rw [integral_const_mul]
      _ ≤ ENNReal.ofReal (C * N ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hint hC)
  have hbound := eLpNorm_two_le_ofReal_sqrt (mul_nonneg hC (sq_nonneg N)) hsq
  rw [Real.sqrt_mul hC, Real.sqrt_sq hN,
    ENNReal.ofReal_mul (Real.sqrt_nonneg C)] at hbound
  exact hbound


theorem sq_eLpNorm_two_le_ofReal_mul_of_sq_le_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f q : α → ℝ} {C N : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hf : AEStronglyMeasurable f μ)
    (hq : Integrable q μ) (hq_nn : ∀ x, 0 ≤ q x)
    (hpt : ∀ x, f x ^ 2 ≤ C * q x) (hint : ∫ x, q x ∂μ ≤ N ^ 2) :
    (eLpNorm f 2 μ) ^ 2 ≤ ENNReal.ofReal (C * N ^ 2) := by
  have h := eLpNorm_two_le_sqrt_mul_of_sq_le_mul hC hN hf hq hq_nn hpt hint
  have hzero : (0 : ℝ≥0∞) ≤ eLpNorm f 2 μ := zero_le
  have hsq := mul_self_le_mul_self hzero h
  calc
    (eLpNorm f 2 μ) ^ 2 = eLpNorm f 2 μ * eLpNorm f 2 μ := by rw [sq]
    _ ≤ (ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal N) *
        (ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal N) := hsq
    _ = (ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal (Real.sqrt C)) *
        (ENNReal.ofReal N * ENNReal.ofReal N) := by ring
    _ = ENNReal.ofReal (C * N ^ 2) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg C),
        ← ENNReal.ofReal_mul hN,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg C))]
      congr 1
      rw [Real.mul_self_sqrt hC]
      ring

end
