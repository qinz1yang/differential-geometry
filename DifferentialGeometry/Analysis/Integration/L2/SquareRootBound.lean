module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Integration.LpNorm
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity.UniformDifferenceQuotient

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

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
    rw [DifferentialGeometry.Analysis.Integration.eLpNorm_two_sq_eq_lintegral_enorm_sq f hf]
    calc
      ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (C * q x) ∂μ := lintegral_mono hpt_enn
      _ = ENNReal.ofReal (∫ x, C * q x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hq.const_mul C)
          (Filter.Eventually.of_forall fun x => mul_nonneg hC (hq_nn x))).symm
      _ = ENNReal.ofReal (C * ∫ x, q x ∂μ) := by rw [integral_const_mul]
      _ ≤ ENNReal.ofReal (C * N ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hint hC)
  have hbound := DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean.eLpNorm_two_le_ofReal_sqrt (mul_nonneg hC (sq_nonneg N)) hsq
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
