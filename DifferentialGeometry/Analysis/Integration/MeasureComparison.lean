module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory

theorem integral_le_toReal_mul_integral_of_measure_le_smul {α : Type*}
    [MeasurableSpace α] {μ ν : Measure α} {C : ℝ≥0∞} (hCtop : C ≠ ⊤)
    (hμν : μ ≤ C • ν) {f : α → ℝ} (hf0 : 0 ≤ᵐ[ν] f)
    (hf : Integrable f ν) :
    ∫ x, f x ∂μ ≤ C.toReal * ∫ x, f x ∂ν := by
  rcases eq_or_ne C 0 with rfl | hC0
  · have hμ0 : μ = 0 := le_antisymm (by simpa using hμν) bot_le
    rw [hμ0, integral_zero_measure]
    simp
  · calc
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂(C • ν) :=
        integral_mono_measure hμν
          (hf0.filter_mono (Measure.ae_smul_measure_le C))
          ((integrable_smul_measure hC0 hCtop).2 hf)
      _ = C.toReal * ∫ x, f x ∂ν := by
        rw [integral_smul_measure, smul_eq_mul]

theorem eLpNorm_le_eLpNorm_of_restrict_le_smul_of_ae_eq_zero_off {X : Type*}
    [MeasurableSpace X] {μ ν : Measure X} {K : Set X} (hK : MeasurableSet K)
    {c : ℝ} (hc : 0 ≤ c)
    (h : μ.restrict K ≤ ENNReal.ofReal c • ν.restrict K)
    {f : X → ℝ} (hf0 : ∀ᵐ x ∂μ, x ∉ K → f x = 0) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 ν := by
  have hf_ind : f =ᵐ[μ] K.indicator f := by
    filter_upwards [hf0] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hx hxK]
  rw [eLpNorm_congr_ae hf_ind, eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  calc
    eLpNorm f 2 (μ.restrict K) ≤
        eLpNorm f 2 (ENNReal.ofReal c • ν.restrict K) :=
      eLpNorm_mono_measure f h
    _ = ENNReal.ofReal c ^ ((1 / 2 : ℝ≥0∞).toReal) •
        eLpNorm f 2 (ν.restrict K) := by
      rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    _ = ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 (ν.restrict K) := by
      have hhalf : ((1 / 2 : ℝ≥0∞).toReal : ℝ) = (1 : ℝ) / 2 := by
        rw [show (1 / 2 : ℝ≥0∞) = (1 : ℝ≥0∞) / 2 from rfl]
        simp
      rw [hhalf, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg hc (by positivity), smul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 ν :=
      mul_le_mul' le_rfl (eLpNorm_mono_measure f Measure.restrict_le_self)

end MeasureTheory

end
