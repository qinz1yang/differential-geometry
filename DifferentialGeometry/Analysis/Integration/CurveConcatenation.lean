module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem ae_eq_piecewise_Iic_of_germ_local
    {M : Type*} [TopologicalSpace M] {ρ : (ℝ → M) → ℝ → ℝ}
    (hρ : ∀ (gamma delta : ℝ → M) (s : ℝ),
      gamma =ᶠ[𝓝 s] delta → ρ gamma s = ρ delta s)
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (gamma0 gamma1 : ℝ → M) :
    (ρ gamma0 =ᵐ[volume.restrict (Set.uIoc a c)]
      ρ (Set.piecewise (Set.Iic c) gamma0 gamma1)) ∧
    (ρ gamma1 =ᵐ[volume.restrict (Set.uIoc c b)]
      ρ (Set.piecewise (Set.Iic c) gamma0 gamma1)) := by
  classical
  let gamma : ℝ → M := Set.piecewise (Set.Iic c) gamma0 gamma1
  have hleft : ρ gamma0 =ᵐ[volume.restrict (Set.uIoc a c)] ρ gamma := by
    filter_upwards
      [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
        MeasureTheory.Measure.ae_ne (volume.restrict (Set.uIoc a c)) c]
      with s hs hsc
    have hs' : s ∈ Set.Ioc a c := by
      simpa only [Set.uIoc_of_le hac] using hs
    have hlt : s < c := lt_of_le_of_ne hs'.2 hsc
    apply hρ gamma0 gamma s
    filter_upwards [Iio_mem_nhds hlt] with r hr
    exact ((Set.Iic c).piecewise_eq_of_mem gamma0 gamma1
      (Set.mem_Iic.mpr hr.le)).symm
  have hright : ρ gamma1 =ᵐ[volume.restrict (Set.uIoc c b)] ρ gamma := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
    have hs' : s ∈ Set.Ioc c b := by
      simpa only [Set.uIoc_of_le hcb] using hs
    apply hρ gamma1 gamma s
    filter_upwards [Ioi_mem_nhds hs'.1] with r hr
    exact ((Set.Iic c).piecewise_eq_of_notMem gamma0 gamma1
      (by simpa only [Set.mem_Iic] using not_le_of_gt hr)).symm
  exact ⟨hleft, hright⟩

theorem intervalIntegral_curveDensity_piecewise_Iic
    {M : Type*} [TopologicalSpace M] {ρ : (ℝ → M) → ℝ → ℝ}
    (hρ : ∀ (gamma delta : ℝ → M) (s : ℝ),
      gamma =ᶠ[𝓝 s] delta → ρ gamma s = ρ delta s)
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (gamma0 gamma1 : ℝ → M)
    (h0 : IntervalIntegrable (ρ gamma0) volume a c)
    (h1 : IntervalIntegrable (ρ gamma1) volume c b) :
    IntervalIntegrable (ρ (Set.piecewise (Set.Iic c) gamma0 gamma1)) volume a b ∧
    ∫ s in a..b, ρ (Set.piecewise (Set.Iic c) gamma0 gamma1) s =
      (∫ s in a..c, ρ gamma0 s) + (∫ s in c..b, ρ gamma1 s) := by
  obtain ⟨hleft, hright⟩ :=
    ae_eq_piecewise_Iic_of_germ_local hρ hac hcb gamma0 gamma1
  refine ⟨(h0.congr_ae hleft).trans (h1.congr_ae hright), ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h0.congr_ae hleft) (h1.congr_ae hright),
    intervalIntegral.integral_congr_ae_restrict hleft.symm,
    intervalIntegral.integral_congr_ae_restrict hright.symm]

end DifferentialGeometry.Analysis
