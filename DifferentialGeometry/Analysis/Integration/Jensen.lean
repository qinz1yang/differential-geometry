module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem lintegral_rpow_le_lintegral_rpow_of_isProbabilityMeasure
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 1 ≤ r) {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) :
    (∫⁻ a, g a ∂ν) ^ r ≤ ∫⁻ a, g a ^ r ∂ν := by
  classical
  by_cases hr_one : r = 1
  · simp [hr_one]
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_gt_one : 1 < r := lt_of_le_of_ne hr (Ne.symm hr_one)
  set q : ℝ := Real.conjExponent r with hq_def
  have hHC : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr_gt_one
  have hone_meas : AEMeasurable (fun _ : α => (1 : ℝ≥0∞)) ν := aemeasurable_const
  have hHolder :
      (∫⁻ s, g s * 1 ∂ν) ≤
        (∫⁻ s, (g s) ^ r ∂ν) ^ (1 / r) *
          (∫⁻ s, (1 : ℝ≥0∞) ^ q ∂ν) ^ (1 / q) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := ν) hHC hg hone_meas
    simpa using this
  have hone_lint : ∫⁻ s, (1 : ℝ≥0∞) ^ q ∂ν = 1 := by simp
  have hsimp_left : (∫⁻ s, g s * 1 ∂ν) = ∫⁻ s, g s ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards with s using mul_one _
  rw [hsimp_left, hone_lint, ENNReal.one_rpow, mul_one] at hHolder
  have hpow :
      (∫⁻ s, g s ∂ν) ^ r ≤ ((∫⁻ s, (g s) ^ r ∂ν) ^ (1 / r)) ^ r :=
    ENNReal.rpow_le_rpow hHolder hr_pos.le
  refine hpow.trans ?_
  rw [← ENNReal.rpow_mul, show (1 / r) * r = 1 by field_simp, ENNReal.rpow_one]

end DifferentialGeometry.Analysis
