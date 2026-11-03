module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Analysis.ODE.DiniComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace DifferentialGeometry.Analysis

theorem gronwall_integrating_factor {φ φ' A : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hφc : ContinuousOn φ (Set.Icc a b))
    (hφ : ∀ s ∈ Set.Ioo a b, HasDerivAt φ (φ' s) s)
    (hAc : ContinuousOn A (Set.Icc a b))
    (_hprod : ∀ s ∈ Set.Icc a b, 0 ≤ A s * φ s)
    (hbound : ∀ s ∈ Set.Ioo a b, |φ' s| ≤ A s * φ s) :
    φ b ≤ Real.exp (∫ s in a..b, A s) * φ a ∧
      φ a ≤ Real.exp (∫ s in a..b, A s) * φ b := by
  let Φ : ℝ → ℝ := fun t => ∫ s in a..t, A s
  have hAint : ∀ t ∈ Set.Icc a b, IntervalIntegrable A volume a t := by
    intro t ht
    have hcontOn : ContinuousOn A (uIcc a t) := by
      rw [uIcc_of_le ht.1]
      exact hAc.mono (Set.Icc_subset_Icc le_rfl ht.2)
    exact hcontOn.intervalIntegrable
  have hΦderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt Φ (A t) t := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
    have hcont : ContinuousAt A t := hAc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hmeas : StronglyMeasurableAtFilter A (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
        (hAc.mono Ioo_subset_Icc_self) t ht
    exact intervalIntegral.integral_hasDerivAt_right (hAint t htIcc) hmeas hcont
  have hΦc : ContinuousOn Φ (Set.Icc a b) := by
    have hIntOn : IntegrableOn A (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact hAc.integrableOn_compact isCompact_Icc
    have h := intervalIntegral.continuousOn_primitive_interval hIntOn
    simpa [Φ, uIcc_of_le hab] using h
  let F : ℝ → ℝ := fun t => Real.exp (-(Φ t)) * φ t
  have hFderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt F (Real.exp (-(Φ t)) * (φ' t - A t * φ t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.exp (-(Φ t)))
        (Real.exp (-(Φ t)) * (-(A t))) t :=
      (hΦderiv t ht).neg.exp
    have h2 := h1.mul (hφ t ht)
    convert h2 using 1
    ring
  have hFcont : ContinuousOn F (Set.Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hΦc.neg).mul hφc
  have hFanti : AntitoneOn F (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hFcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hFderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hFderiv t ht).deriv]
      have hb := hbound t ht
      have hle : φ' t - A t * φ t ≤ 0 := by
        have h := (abs_le.mp hb).2
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
  have hanti := hFanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hFa : F a = φ a := by simp [F, Φ]
  have hFb : F b = Real.exp (-(∫ s in a..b, A s)) * φ b := by simp [F, Φ]
  rw [hFa, hFb] at hanti
  have hExp : 0 < Real.exp (∫ s in a..b, A s) := Real.exp_pos _
  have hcancel : Real.exp (∫ s in a..b, A s) *
      Real.exp (-(∫ s in a..b, A s)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  constructor
  · calc
      φ b = Real.exp (∫ s in a..b, A s) *
          (Real.exp (-(∫ s in a..b, A s)) * φ b) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ ≤ Real.exp (∫ s in a..b, A s) * φ a :=
        mul_le_mul_of_nonneg_left hanti hExp.le
  · let G : ℝ → ℝ := fun t => Real.exp (Φ t) * φ t
    have hGderiv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt G (Real.exp (Φ t) * (A t * φ t + φ' t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun t => Real.exp (Φ t))
          (Real.exp (Φ t) * A t) t := (hΦderiv t ht).exp
      have h2 := h1.mul (hφ t ht)
      convert h2 using 1
      ring
    have hGcont : ContinuousOn G (Set.Icc a b) :=
      (Real.continuous_exp.comp_continuousOn hΦc).mul hφc
    have hGmono : MonotoneOn G (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hGcont
      · intro t ht
        rw [interior_Icc] at ht
        exact (hGderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hGderiv t ht).deriv]
        have hb := hbound t ht
        have hle : 0 ≤ A t * φ t + φ' t := by
          have h := (abs_le.mp hb).1
          linarith
        exact mul_nonneg (Real.exp_pos _).le hle
    have hmono := hGmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hGa : G a = φ a := by simp [G, Φ]
    have hGb : G b = Real.exp (∫ s in a..b, A s) * φ b := by simp [G, Φ]
    rwa [hGa, hGb] at hmono

end DifferentialGeometry.Analysis


namespace DifferentialGeometry.Analysis

theorem integratingFactor_mul_le_of_upperRight_slope
    {f lam g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hlam : ContinuousOn lam (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b))
    (hslope : ∀ t ∈ Set.Ico a b, ∀ ε > 0, ∃ δ > 0,
      ∀ h ∈ Set.Ioo (0 : ℝ) δ, t + h ≤ b →
        (f (t + h) - f t) / h ≤ -lam t * f t + g t + ε) :
    ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc s b,
      Real.exp (∫ v in s..t, lam v) * f t ≤
        f s + ∫ v in s..t, Real.exp (∫ w in s..v, lam w) * g v := by
  intro s hs t ht
  have hst : s ≤ t := ht.1
  have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
  have hmain := DifferentialGeometry.Analysis.ODE.area_comparison_ode
    f lam g s t hst (hf.mono hsub) (hlam.mono hsub) (hg.mono hsub) ∅
    (fun v hv _ ε hε => by
      obtain ⟨δ, hδpos, hδ⟩ :=
        hslope v ⟨le_trans hs.1 hv.1, lt_of_lt_of_le hv.2 ht.2⟩ ε hε
      exact ⟨δ, hδpos, fun h hh hvt => hδ h hh (hvt.trans ht.2)⟩)
  simpa using hmain

end DifferentialGeometry.Analysis
