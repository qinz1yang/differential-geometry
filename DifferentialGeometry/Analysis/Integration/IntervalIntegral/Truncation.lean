module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Integration

theorem tendsto_intervalIntegral_weighted_truncation {H : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hH : IntervalIntegrable H volume 0 b) :
    Tendsto (fun a => ∫ s in a..b, ((s - a) / s) ^ 2 * H s) (𝓝[>] 0)
      (𝓝 (∫ s in 0..b, H s)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) b)
  let F : ℝ → ℝ → ℝ := fun a =>
    (Ioi a).indicator (fun s => ((s - a) / s) ^ 2 * H s)
  have hHi : Integrable H μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hH
  have hmeas (a : ℝ) : AEStronglyMeasurable (F a) μ := by
    have hcoef : Measurable (fun s : ℝ => ((s - a) / s) ^ 2) :=
      ((measurable_id.sub measurable_const).div measurable_id).pow_const 2
    have hprod : AEStronglyMeasurable
        (fun s : ℝ => ((s - a) / s) ^ 2 * H s) μ :=
      hcoef.aestronglyMeasurable.mul hHi.aestronglyMeasurable
    exact hprod.indicator measurableSet_Ioi
  have hbound : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂μ, ‖F a s‖ ≤ ‖H s‖ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases has : a < s
    · have hq0 : 0 ≤ (s - a) / s :=
        div_nonneg (sub_nonneg.mpr has.le) hs.1.le
      have ha0 : (0 : ℝ) < a := ha
      have hq1 : (s - a) / s ≤ 1 :=
        (div_le_one hs.1).mpr (by linarith)
      have hq2 : ((s - a) / s) ^ 2 ≤ 1 :=
        (sq_le_one_iff₀ hq0).mpr hq1
      have hFas : F a s = ((s - a) / s) ^ 2 * H s := by
        simp only [F, Set.indicator_of_mem (show s ∈ Ioi a from has)]
      rw [hFas, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg (H s)) hq2
    · simp only [F, Set.indicator_of_notMem (show s ∉ Ioi a from has), norm_zero]
      exact norm_nonneg _
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun a => F a s) (𝓝[>] (0 : ℝ)) (𝓝 (H s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hevent : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < s :=
      (eventually_lt_nhds hs.1).filter_mono nhdsWithin_le_nhds
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hcoef : Tendsto (fun a : ℝ => ((s - a) / s) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [sub_zero, div_self hs.1.ne', one_pow] using
        (((tendsto_const_nhds (x := s)).sub hid).div_const s).pow 2
    have hprod : Tendsto (fun a : ℝ => ((s - a) / s) ^ 2 * H s)
        (𝓝[>] (0 : ℝ)) (𝓝 (H s)) := by
      simpa only [one_mul] using hcoef.mul tendsto_const_nhds
    apply hprod.congr'
    filter_upwards [hevent] with a ha
    simp only [F, Set.indicator_of_mem (show s ∈ Ioi a from ha)]
  have hmain := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s => ‖H s‖) (Eventually.of_forall hmeas) hbound hHi.norm hlim
  rw [← intervalIntegral.integral_of_le hb.le] at hmain
  apply hmain.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with a ha hav
  change (∫ s, F a s ∂μ) = _
  dsimp only [F]
  rw [MeasureTheory.integral_indicator measurableSet_Ioi]
  change (∫ s, ((s - a) / s) ^ 2 * H s ∂(volume.restrict (Ioc 0 b)).restrict (Ioi a)) = _
  rw [Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi a ∩ Ioc (0 : ℝ) b = Ioc a b := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, ha.trans h.1, h.2⟩
  rw [hset, intervalIntegral.integral_of_le hav.le]

end DifferentialGeometry.Analysis.Integration
