module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem norm_sub_sq_le_mul_integral_deriv_sq
    {b : ℝ → F} {C : ℝ≥0} (hb : LipschitzWith C b) {a t : ℝ} (hat : a ≤ t) :
    ‖b t - b a‖ ^ 2 ≤ (t - a) * ∫ s in a..t, ‖deriv b s‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Icc a t)
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hd : MemLp (deriv b) 2 μ :=
    MemLp.of_bound (aestronglyMeasurable_deriv b _) C
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hb)
  have hac : AbsolutelyContinuousOnInterval b a t :=
    hb.lipschitzOnWith.absolutelyContinuousOnInterval
  have hnorm : ‖b t - b a‖ ≤ ∫ s, ‖deriv b s‖ ∂μ := by
    rw [← hac.integral_deriv_eq_sub_vector]
    calc
      _ ≤ ∫ s in uIoc a t, ‖deriv b s‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ = ∫ s, ‖deriv b s‖ ∂μ := by
        rw [uIoc_of_le hat]
        exact integral_Icc_eq_integral_Ioc.symm
  have hholder : (∫ s, ‖deriv b s‖ ∂μ) ≤
      Real.sqrt (t - a) * Real.sqrt (∫ s, ‖deriv b s‖ ^ 2 ∂μ) := by
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => ‖deriv b s‖)
      (by simpa using (memLp_const (p := 2) (μ := μ) (1 : ℝ)))
      (by simpa using hd.norm)
    simpa only [norm_one, norm_norm, one_mul, one_pow, integral_const, Measure.real, μ,
      Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hat), smul_eq_mul, mul_one,
      Real.one_rpow, Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hnonneg : 0 ≤ ∫ s, ‖deriv b s‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hsq : ‖b t - b a‖ ^ 2 ≤
      (Real.sqrt (t - a) * Real.sqrt (∫ s, ‖deriv b s‖ ^ 2 ∂μ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hholder) 2
  rw [intervalIntegral.integral_of_le hat, ← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ (Real.sqrt (t - a) * Real.sqrt (∫ s, ‖deriv b s‖ ^ 2 ∂μ)) ^ 2 := hsq
    _ = (t - a) * ∫ s in Icc a t, ‖deriv b s‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hat), Real.sq_sqrt hnonneg]

end Sobolev
end Analysis
end DifferentialGeometry
