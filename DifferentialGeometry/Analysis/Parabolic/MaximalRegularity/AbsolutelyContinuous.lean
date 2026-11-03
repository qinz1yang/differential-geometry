module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem hasDerivAt_toFun_of_deriv_ae_eq_continuousOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : ℝ} (u : timeH1 X T) {R : ℝ → X}
    (hR : ContinuousOn R (Set.Ioo 0 T))
    (h : u.deriv =ᵐ[timeMeasure T] R) :
    ∀ t ∈ Set.Ioo 0 T, HasDerivAt (timeH1.toFun u) (R t) t := by
  intro s hs
  obtain ⟨hs0, hsT⟩ := hs
  have hsmem : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs0, hsT⟩
  have hTpos : (0 : ℝ) ≤ T := hs0.le.trans hsT.le
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hTpos⟩
  have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs0.le, hsT.le⟩
  have hderiv_int : IntervalIntegrable (fun r => u.deriv r) volume 0 s :=
    u.intervalIntegrable_deriv h0mem hsIcc
  have hR_int : IntervalIntegrable R volume 0 s := by
    have hsub : Set.uIoc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) T :=
      (Set.uIoc_subset_uIcc).trans (Set.uIcc_subset_Icc h0mem hsIcc)
    have hae := ae_restrict_of_ae_restrict_of_subset (μ := volume) hsub h
    exact hderiv_int.congr_ae hae
  have hR_at : ContinuousAt R s :=
    hR.continuousAt (isOpen_Ioo.mem_nhds hsmem)
  have hR_meas : StronglyMeasurableAtFilter R (𝓝 s) volume :=
    hR.stronglyMeasurableAtFilter isOpen_Ioo s hsmem
  have hftc_R : HasDerivAt (fun r => ∫ x in (0 : ℝ)..r, R x) (R s) s :=
    intervalIntegral.integral_hasDerivAt_right hR_int hR_meas hR_at
  have heq : (fun r => ∫ x in (0 : ℝ)..r, u.deriv x)
      =ᶠ[nhds s] fun r => ∫ x in (0 : ℝ)..r, R x := by
    filter_upwards [Ioo_mem_nhds hs0 hsT] with r hr
    refine intervalIntegral.integral_congr_ae ?_
    have hrIcc : r ∈ Set.Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le⟩
    have hsub : Set.uIoc (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) T :=
      (Set.uIoc_subset_uIcc).trans (Set.uIcc_subset_Icc h0mem hrIcc)
    have hae := ae_restrict_of_ae_restrict_of_subset (μ := volume) hsub h
    rw [ae_restrict_iff' measurableSet_uIoc] at hae
    filter_upwards [hae] with x hx hxmem
    exact hx hxmem
  have hftc_u : HasDerivAt (fun r => ∫ x in (0 : ℝ)..r, u.deriv x) (R s) s :=
    hftc_R.congr_of_eventuallyEq heq
  have hconst : HasDerivAt (timeH1.toFun u) (R s) s := by
    have h' := hftc_u.const_add u.initial
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards with r
    rw [timeH1.toFun_apply]
  exact hconst

end DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

end
