module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry
namespace Analysis

theorem integral_sqrt_le_sqrt_mul_sqrt_integral {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq0 : ∀ t ∈ Set.Icc a b, 0 ≤ q t)
    (hq : IntegrableOn q (Set.Icc a b)) :
    ∫ t in a..b, Real.sqrt (q t) ≤
      Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, q t) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hqIoc : Integrable q μ := hq.mono_set Set.Ioc_subset_Icc_self
  have hqae : 0 ≤ᵐ[μ] q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hq0 t ⟨ht.1.le, ht.2⟩
  have hsqrt_meas : AEStronglyMeasurable (fun t => Real.sqrt (q t)) μ :=
    (hqIoc.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable
  have hsqrt_mem_two : MemLp (fun t => Real.sqrt (q t)) 2 μ := by
    rw [memLp_two_iff_integrable_sq hsqrt_meas]
    exact hqIoc.congr (hqae.mono fun t ht => (Real.sq_sqrt ht).symm)
  have hsqrt_mem : MemLp (fun t => Real.sqrt (q t)) (ENNReal.ofReal 2) μ := by
    norm_num at hsqrt_mem_two ⊢
    exact hsqrt_mem_two
  have hone_mem : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    simpa using (memLp_const (p := (2 : ℝ≥0∞)) (1 : ℝ) :
      MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (ae_of_all _ fun t => Real.sqrt_nonneg (q t))
    (ae_of_all _ fun _ => zero_le_one) hsqrt_mem hone_mem
  have hsquares : ∫ t, Real.sqrt (q t) ^ (2 : ℝ) ∂μ = ∫ t, q t ∂μ := by
    exact integral_congr_ae (hqae.mono fun t ht => by
      change Real.sqrt (q t) ^ (2 : ℝ) = q t
      rw [Real.rpow_two, Real.sq_sqrt ht])
  have hone : ∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ = b - a := by
    simp [μ, hab]
  rw [hsquares, hone, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  change ∫ t, Real.sqrt (q t) ∂μ ≤
    Real.sqrt (b - a) * Real.sqrt (∫ t, q t ∂μ)
  calc
    ∫ t, Real.sqrt (q t) ∂μ = ∫ t, Real.sqrt (q t) * 1 ∂μ := by simp
    _ ≤ Real.sqrt (∫ t, q t ∂μ) * Real.sqrt (b - a) := hholder
    _ = Real.sqrt (b - a) * Real.sqrt (∫ t, q t ∂μ) := mul_comm _ _

end Analysis
end DifferentialGeometry
