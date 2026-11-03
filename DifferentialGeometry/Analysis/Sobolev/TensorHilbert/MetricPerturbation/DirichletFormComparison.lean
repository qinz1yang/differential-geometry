module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

theorem dirichletForm_comparison_le
    {X : Type*} [MeasurableSpace X] {μ ν : MeasureTheory.Measure X} {C : ℝ≥0∞}
    (hC0 : C ≠ 0) (hCtop : C ≠ ⊤) (hμν : μ ≤ C • ν)
    {F D : X → ℝ} {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hD0 : ∀ x, 0 ≤ D x) (hFint : MeasureTheory.Integrable F μ)
    (hDintμ : MeasureTheory.Integrable D μ)
    (hDintν : MeasureTheory.Integrable D ν)
    (hFD : ∀ x, F x ≤ (1 + δ / (1 - δ)) * D x) :
    ∫ x, F x ∂μ ≤ C.toReal * (1 + δ / (1 - δ)) * ∫ x, D x ∂ν := by
  have hden : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hκ0 : 0 ≤ δ / (1 - δ) := div_nonneg hδ_nn hden.le
  have hcoef : 0 ≤ 1 + δ / (1 - δ) := by linarith only [hκ0]
  have hpoint : ∫ x, F x ∂μ ≤
      (1 + δ / (1 - δ)) * ∫ x, D x ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hFint (hDintμ.const_mul _) hFD
  have hDCν : MeasureTheory.Integrable D (C • ν) :=
    (MeasureTheory.integrable_smul_measure hC0 hCtop).2 hDintν
  have hmeasure : ∫ x, D x ∂μ ≤ C.toReal * ∫ x, D x ∂ν := by
    calc
      ∫ x, D x ∂μ ≤ ∫ x, D x ∂(C • ν) :=
        MeasureTheory.integral_mono_measure hμν
          (Filter.Eventually.of_forall hD0) hDCν
      _ = C.toReal * ∫ x, D x ∂ν := by
        rw [MeasureTheory.integral_smul_measure, smul_eq_mul]
  calc
    ∫ x, F x ∂μ ≤ (1 + δ / (1 - δ)) * ∫ x, D x ∂μ := hpoint
    _ ≤ (1 + δ / (1 - δ)) * (C.toReal * ∫ x, D x ∂ν) :=
      mul_le_mul_of_nonneg_left hmeasure hcoef
    _ = C.toReal * (1 + δ / (1 - δ)) * ∫ x, D x ∂ν := by ring

theorem dirichletForm_comparison_ge
    {X : Type*} [MeasurableSpace X] {μ ν : MeasureTheory.Measure X} {C : ℝ≥0∞}
    (hC0 : C ≠ 0) (hCtop : C ≠ ⊤) (hνμ : ν ≤ C • μ)
    {F D : X → ℝ} {δ : ℝ} (hδ_half : δ < 1 / 2) (hδ_nn : 0 ≤ δ)
    (hD0 : ∀ x, 0 ≤ D x) (hFint : MeasureTheory.Integrable F μ)
    (hDintμ : MeasureTheory.Integrable D μ)
    (hDF : ∀ x, (1 - δ / (1 - δ)) * D x ≤ F x) :
    (1 - δ / (1 - δ)) * ∫ x, D x ∂ν ≤ C.toReal * ∫ x, F x ∂μ := by
  have hδ_lt : δ < 1 := lt_trans hδ_half (by norm_num)
  have hden : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hκ0 : 0 ≤ δ / (1 - δ) := div_nonneg hδ_nn hden.le
  have hcoef : 0 ≤ 1 - δ / (1 - δ) := by
    have hfrac : δ / (1 - δ) < 1 := (div_lt_one hden).2 (by linarith only [hδ_half])
    linarith only [hfrac]
  have hpoint : (1 - δ / (1 - δ)) * ∫ x, D x ∂μ ≤ ∫ x, F x ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono (hDintμ.const_mul _) hFint hDF
  have hDCμ : MeasureTheory.Integrable D (C • μ) :=
    (MeasureTheory.integrable_smul_measure hC0 hCtop).2 hDintμ
  have hmeasure : ∫ x, D x ∂ν ≤ C.toReal * ∫ x, D x ∂μ := by
    calc
      ∫ x, D x ∂ν ≤ ∫ x, D x ∂(C • μ) :=
        MeasureTheory.integral_mono_measure hνμ
          (Filter.Eventually.of_forall hD0) hDCμ
      _ = C.toReal * ∫ x, D x ∂μ := by
        rw [MeasureTheory.integral_smul_measure, smul_eq_mul]
  calc
    (1 - δ / (1 - δ)) * ∫ x, D x ∂ν ≤
        (1 - δ / (1 - δ)) * (C.toReal * ∫ x, D x ∂μ) :=
      mul_le_mul_of_nonneg_left hmeasure hcoef
    _ = C.toReal * ((1 - δ / (1 - δ)) * ∫ x, D x ∂μ) := by ring
    _ ≤ C.toReal * ∫ x, F x ∂μ :=
      mul_le_mul_of_nonneg_left hpoint ENNReal.toReal_nonneg

theorem dirichletForm_comparison
    {X : Type*} [MeasurableSpace X] {μ ν : MeasureTheory.Measure X} {C : ℝ≥0∞}
    (hC0 : C ≠ 0) (hCtop : C ≠ ⊤) (hμν : μ ≤ C • ν) (hνμ : ν ≤ C • μ)
    {F D : X → ℝ} {δ : ℝ} (hδ_half : δ < 1 / 2) (hδ_nn : 0 ≤ δ)
    (hD0 : ∀ x, 0 ≤ D x) (hFint : MeasureTheory.Integrable F μ)
    (hDintμ : MeasureTheory.Integrable D μ)
    (hDintν : MeasureTheory.Integrable D ν)
    (hFD : ∀ x, F x ≤ (1 + δ / (1 - δ)) * D x)
    (hDF : ∀ x, (1 - δ / (1 - δ)) * D x ≤ F x) :
    (∫ x, F x ∂μ ≤ C.toReal * (1 + δ / (1 - δ)) * ∫ x, D x ∂ν) ∧
      ((1 - δ / (1 - δ)) * ∫ x, D x ∂ν ≤ C.toReal * ∫ x, F x ∂μ) :=
  ⟨dirichletForm_comparison_le hC0 hCtop hμν
      (lt_trans hδ_half (by norm_num)) hδ_nn hD0 hFint hDintμ hDintν hFD,
    dirichletForm_comparison_ge hC0 hCtop hνμ hδ_half hδ_nn hD0 hFint hDintμ hDF⟩

end DifferentialGeometry.Analysis.Sobolev
