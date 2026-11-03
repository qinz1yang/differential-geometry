module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis.Integration

private theorem intervalIntegral_pos_of_continuousOn
    {g : ℝ → ℝ} {b r : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 b))
    (hgpos : ∀ t ∈ Set.Ioo 0 b, 0 < g t)
    (hr : 0 < r) (hrb : r < b) :
    0 < ∫ t in (0 : ℝ)..r, g t := by
  refine intervalIntegral.integral_pos hr ?_ ?_ ?_
  · exact hg.mono (Set.Icc_subset_Icc_right hrb.le)
  · intro t ht
    exact (hgpos t ⟨ht.1, lt_of_le_of_lt ht.2 hrb⟩).le
  · refine ⟨r / 2, ⟨by positivity, by linarith⟩, ?_⟩
    exact hgpos (r / 2) ⟨by positivity, by linarith⟩

theorem eventually_intervalIntegral_ratio_between
    {f g : ℝ → ℝ} {b c C : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Set.Icc 0 b))
    (hg : ContinuousOn g (Set.Icc 0 b))
    (hgpos : ∀ t ∈ Set.Ioo 0 b, 0 < g t)
    (hfg : ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ f t / g t ∧ f t / g t ≤ C) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c * (∫ t in (0 : ℝ)..r, g t) ≤ ∫ t in (0 : ℝ)..r, f t ∧
      (∫ t in (0 : ℝ)..r, f t) ≤ C * ∫ t in (0 : ℝ)..r, g t := by
  rw [eventually_nhdsWithin_iff] at hfg
  obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhds_iff.mp hfg
  have hδevent : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ :=
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left) (Iio_mem_nhds hδ)
  have hbevent : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < b :=
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left) (Iio_mem_nhds hb)
  filter_upwards [self_mem_nhdsWithin, hδevent, hbevent] with r hr hrd hrb
  have hrpos : (0 : ℝ) < r := hr
  have hfint : IntervalIntegrable f volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) (a := 0) (b := r)
      hrpos.le (hf.mono (Set.Icc_subset_Icc_right hrb.le))
  have hgint : IntervalIntegrable g volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) (a := 0) (b := r)
      hrpos.le (hg.mono (Set.Icc_subset_Icc_right hrb.le))
  have hlow : ∀ t ∈ Set.Ioo (0 : ℝ) r, c * g t ≤ f t := by
    intro t ht
    have htδ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans hrd
    have hgt : 0 < g t := hgpos t ⟨ht.1, ht.2.trans_le hrb.le⟩
    exact (le_div_iff₀ hgt).mp (hδP htδ ht.1).1
  have hupp : ∀ t ∈ Set.Ioo (0 : ℝ) r, f t ≤ C * g t := by
    intro t ht
    have htδ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans hrd
    have hgt : 0 < g t := hgpos t ⟨ht.1, ht.2.trans_le hrb.le⟩
    exact (div_le_iff₀ hgt).mp (hδP htδ ht.1).2
  constructor
  · calc
      c * (∫ t in (0 : ℝ)..r, g t) =
          ∫ t in (0 : ℝ)..r, c * g t :=
        (intervalIntegral.integral_const_mul c g).symm
      _ ≤ ∫ t in (0 : ℝ)..r, f t := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
          hrpos.le ?_ ?_ hlow
        · exact ContinuousOn.intervalIntegrable_of_Icc (μ := volume)
            (a := 0) (b := r) hrpos.le
            (ContinuousOn.const_mul
              (hg.mono (Set.Icc_subset_Icc_right hrb.le)) c)
        · exact hfint
  · calc
      (∫ t in (0 : ℝ)..r, f t) ≤
          ∫ t in (0 : ℝ)..r, C * g t := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
          hrpos.le ?_ ?_ hupp
        · exact hfint
        · exact ContinuousOn.intervalIntegrable_of_Icc (μ := volume)
            (a := 0) (b := r) hrpos.le
            (ContinuousOn.const_mul
              (hg.mono (Set.Icc_subset_Icc_right hrb.le)) C)
      _ = C * ∫ t in (0 : ℝ)..r, g t :=
        intervalIntegral.integral_const_mul C g

theorem tendsto_intervalIntegral_ratio_of_tendsto_ratio
    {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Set.Icc 0 b))
    (hg : ContinuousOn g (Set.Icc 0 b))
    (hgpos : ∀ t ∈ Set.Ioo 0 b, 0 < g t)
    (hlim : Tendsto (fun t => f t / g t) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun r => (∫ t in (0 : ℝ)..r, f t) /
      (∫ t in (0 : ℝ)..r, g t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hclose : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |f t / g t - 1| < ε / 2 :=
    ((tendsto_order.1 hlim).1 (1 - ε / 2) (by linarith)).and
      ((tendsto_order.1 hlim).2 (1 + ε / 2) (by linarith))
      |>.mono fun t ht => abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [eventually_nhdsWithin_iff] at hclose
  obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhds_iff.mp hclose
  have hδevent : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ :=
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left) (Iio_mem_nhds hδ)
  have hbevent : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < b :=
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left) (Iio_mem_nhds hb)
  filter_upwards [self_mem_nhdsWithin, hδevent, hbevent] with r hr hrd hrb
  have hrpos : (0 : ℝ) < r := hr
  have hfint : IntervalIntegrable f volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) (a := 0) (b := r)
      hrpos.le (hf.mono (Set.Icc_subset_Icc_right hrb.le))
  have hgint : IntervalIntegrable g volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) (a := 0) (b := r)
      hrpos.le (hg.mono (Set.Icc_subset_Icc_right hrb.le))
  have hden : 0 < ∫ t in (0 : ℝ)..r, g t :=
    intervalIntegral_pos_of_continuousOn hg hgpos hrpos hrb
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) r, |f t - g t| ≤ (ε / 2) * g t := by
    intro t ht
    have htδ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans hrd
    have htclose := hδP htδ ht.1
    have hgt : 0 < g t := hgpos t ⟨ht.1, ht.2.trans_le hrb.le⟩
    have hfg : f t - g t = g t * (f t / g t - 1) := by
      field_simp [hgt.ne']
    rw [hfg, abs_mul, abs_of_pos hgt]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left htclose.le hgt.le
  have hbound : |∫ t in (0 : ℝ)..r, (f t - g t)| ≤
      (ε / 2) * ∫ t in (0 : ℝ)..r, g t := by
    calc
      |∫ t in (0 : ℝ)..r, (f t - g t)| ≤
          ∫ t in (0 : ℝ)..r, |f t - g t| :=
        intervalIntegral.abs_integral_le_integral_abs hrpos.le
      _ ≤ ∫ t in (0 : ℝ)..r, (ε / 2) * g t := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hrpos.le ?_ ?_ hpoint
        · exact ContinuousOn.intervalIntegrable_of_Icc (μ := volume) (a := 0) (b := r)
            hrpos.le (continuous_abs.comp_continuousOn
              ((hf.mono (Set.Icc_subset_Icc_right hrb.le)).sub
                (hg.mono (Set.Icc_subset_Icc_right hrb.le))))
        · exact ContinuousOn.intervalIntegrable_of_Icc (μ := volume) (a := 0) (b := r)
            hrpos.le (ContinuousOn.const_mul
              (hg.mono (Set.Icc_subset_Icc_right hrb.le)) (ε / 2))
      _ = (ε / 2) * ∫ t in (0 : ℝ)..r, g t :=
        intervalIntegral.integral_const_mul (ε / 2) g
  have hsub : ∫ t in (0 : ℝ)..r, (f t - g t) =
      (∫ t in (0 : ℝ)..r, f t) - ∫ t in (0 : ℝ)..r, g t :=
    intervalIntegral.integral_sub hfint hgint
  have hratio : (∫ t in (0 : ℝ)..r, f t) /
        (∫ t in (0 : ℝ)..r, g t) - 1 =
      (∫ t in (0 : ℝ)..r, (f t - g t)) /
        (∫ t in (0 : ℝ)..r, g t) := by
    rw [hsub]
    field_simp [hden.ne']
  calc
    dist ((∫ t in (0 : ℝ)..r, f t) / (∫ t in (0 : ℝ)..r, g t)) 1 =
        |(∫ t in (0 : ℝ)..r, f t) / (∫ t in (0 : ℝ)..r, g t) - 1| :=
      Real.dist_eq _ _
    _ = |∫ t in (0 : ℝ)..r, (f t - g t)| /
        (∫ t in (0 : ℝ)..r, g t) := by
      rw [hratio, abs_div, abs_of_pos hden]
    _ ≤ ((ε / 2) * ∫ t in (0 : ℝ)..r, g t) /
        (∫ t in (0 : ℝ)..r, g t) :=
      div_le_div_of_nonneg_right hbound hden.le
    _ = ε / 2 := by
      field_simp [hden.ne']
    _ < ε := half_lt_self hε

end DifferentialGeometry.Analysis.Integration

end
