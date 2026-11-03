module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DifferentialGeometry.Analysis.Calculus.ExponentialAsymptotics
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_integral_rpow_mul_exp_neg_div_mul_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (e F : α → ℝ) (a : ℝ)
    (hF : Integrable F μ) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ y, F y ≠ 0 → c ≤ e y) :
    Tendsto (fun t : ℝ => ∫ y, t ^ a * Real.exp (-e y / t) * F y ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim := (Real.tendsto_rpow_mul_exp_neg_div_nhdsGT_zero a hc).mul_const
    (∫ y, ‖F y‖ ∂μ)
  simp only [zero_mul] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  have hbound : ∀ y, ‖t ^ a * Real.exp (-e y / t) * F y‖ ≤
      (t ^ a * Real.exp (-c / t)) * ‖F y‖ := by
    intro y
    by_cases hy : F y = 0
    · simp only [hy, mul_zero, norm_zero, le_refl]
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      exact hgap y hy
  have h := norm_integral_le_of_norm_le (hF.norm.const_mul (t ^ a * Real.exp (-c / t)))
    (Eventually.of_forall hbound)
  rwa [integral_const_mul] at h

end DifferentialGeometry.Analysis
