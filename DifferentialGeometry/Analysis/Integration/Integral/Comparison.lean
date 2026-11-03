module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

theorem setIntegral_le_of_ae_eq_on_sdiff
    {P : Type*} [MeasurableSpace P] {μ : Measure P} {s t : Set P}
    (hs : MeasurableSet s) (hst : s ⊆ t) {f g : P → ℝ}
    (hf : IntegrableOn f t μ) (hg : IntegrableOn g t μ)
    (hfg : f =ᵐ[μ.restrict (t \ s)] g)
    (hle : (∫ x in t, f x ∂μ) ≤ ∫ x in t, g x ∂μ) :
    (∫ x in s, f x ∂μ) ≤ ∫ x in s, g x ∂μ := by
  have hdiff := integral_congr_ae hfg
  rw [setIntegral_sdiff hs hf hst, setIntegral_sdiff hs hg hst] at hdiff
  linarith

end MeasureTheory

end

open Set MeasureTheory

namespace intervalIntegral

theorem integral_ge_of_mul_sq_le {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hint : IntervalIntegrable f volume a b)
    (hlower : ∀ t ∈ Ioo a b, C * t ^ 2 ≤ f t) :
    (C / 3) * (b ^ 3 - a ^ 3) ≤ ∫ t in a..b, f t := by
  have hpoly : IntervalIntegrable (fun t : ℝ => C * t ^ 2) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => C * t ^ 2)).intervalIntegrable _ _
  have hle := integral_mono_on_of_le_Ioo hab hpoly hint hlower
  have heq : (∫ t in a..b, C * t ^ 2) = (C / 3) * (b ^ 3 - a ^ 3) := by
    rw [integral_const_mul, integral_pow]
    norm_num
    ring
  rwa [heq] at hle

end intervalIntegral

namespace DifferentialGeometry.Analysis

theorem intervalIntegrable_and_integral_le_of_abs_le_mul_sq {f : ℝ → ℝ} {l b C : ℝ}
    (hlb : l ≤ b) (hcont : ContinuousOn f (Set.Ioo l b))
    (hbound : ∀ s ∈ Set.Ioo l b, |f s| ≤ C * s ^ 2) :
    IntervalIntegrable f volume l b ∧
      (∫ s in l..b, f s) ≤ (C / 3) * (b ^ 3 - l ^ 3) := by
  have hpoly : IntervalIntegrable (fun s : ℝ => C * s ^ 2) volume l b :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have hfint : IntervalIntegrable f volume l b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlb]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlb).mp hpoly).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        simpa only [Real.norm_eq_abs] using hbound s hs)
  refine ⟨hfint, ?_⟩
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hlb hfint hpoly
    (fun s hs => (le_abs_self (f s)).trans (by
      simpa only [Real.norm_eq_abs] using hbound s hs))
  have hpolyval : (∫ s in l..b, C * s ^ 2) = (C / 3) * (b ^ 3 - l ^ 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rwa [hpolyval] at hle

end DifferentialGeometry.Analysis
