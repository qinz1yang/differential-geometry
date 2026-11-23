module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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

end

open DifferentialGeometry.Analysis.ODE

set_option autoImplicit false

noncomputable section
open Set
namespace DifferentialGeometry.Analysis.ODE

theorem gronwall_log_upper {φ d : ℝ → ℝ} {t u η : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hφ : ∀ s ∈ Icc t u, HasDerivAt φ (d s) s) (hd : ∀ s ∈ Icc t u, d s ≤ η / s * φ s) :
    φ u ≤ (u / t) ^ η * φ t := by
  have hψ : ∀ s ∈ Icc t u, HasDerivAt (fun x => φ x * x ^ (-η))
      (d s * s ^ (-η) + φ s * (-η * s ^ (-η - 1))) s := fun s hs =>
    (hφ s hs).mul (Real.hasDerivAt_rpow_const (Or.inl (ht.trans_le hs.1).ne'))
  have hanti : AntitoneOn (fun x => φ x * x ^ (-η)) (Icc t u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t u)
    · exact fun s hs => (hψ s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hψ s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hspos : 0 < s := ht.trans_le hs'.1
      rw [(hψ s hs').deriv]
      have h1 : s ^ (-η - 1) = s ^ (-η) / s := by
        rw [Real.rpow_sub hspos, Real.rpow_one]
      have h2 := hd s hs'
      have h3 : 0 < s ^ (-η) := Real.rpow_pos_of_pos hspos _
      rw [h1]
      have : d s * s ^ (-η) + φ s * (-η * (s ^ (-η) / s)) =
          (d s - η / s * φ s) * s ^ (-η) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h3.le
  have key := hanti ⟨le_rfl, htu⟩ ⟨htu, le_rfl⟩ htu
  have hupos : 0 < u := ht.trans_le htu
  have hp1 : 0 < u ^ η := Real.rpow_pos_of_pos hupos _
  have hp2 : 0 < t ^ η := Real.rpow_pos_of_pos ht _
  simp only [Real.rpow_neg hupos.le, Real.rpow_neg ht.le, ← div_eq_mul_inv] at key
  rw [div_le_div_iff₀ hp1 hp2] at key
  rw [Real.div_rpow hupos.le ht.le, div_mul_eq_mul_div, le_div_iff₀ hp2]
  linarith [key]

theorem gronwall_log_lower {φ d : ℝ → ℝ} {t u η : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hφ : ∀ s ∈ Icc t u, HasDerivAt φ (d s) s) (hd : ∀ s ∈ Icc t u, -(η / s * φ s) ≤ d s) :
    φ t ≤ (u / t) ^ η * φ u := by
  have hψ : ∀ s ∈ Icc t u, HasDerivAt (fun x => φ x * x ^ η)
      (d s * s ^ η + φ s * (η * s ^ (η - 1))) s := fun s hs =>
    (hφ s hs).mul (Real.hasDerivAt_rpow_const (Or.inl (ht.trans_le hs.1).ne'))
  have hmono : MonotoneOn (fun x => φ x * x ^ η) (Icc t u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t u)
    · exact fun s hs => (hψ s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hψ s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hspos : 0 < s := ht.trans_le hs'.1
      rw [(hψ s hs').deriv]
      have h1 : s ^ (η - 1) = s ^ η / s := by
        rw [Real.rpow_sub hspos, Real.rpow_one]
      have h2 := hd s hs'
      have h3 : 0 < s ^ η := Real.rpow_pos_of_pos hspos _
      rw [h1]
      have : d s * s ^ η + φ s * (η * (s ^ η / s)) =
          (d s + η / s * φ s) * s ^ η := by ring
      rw [this]
      exact mul_nonneg (by linarith) h3.le
  have key := hmono ⟨le_rfl, htu⟩ ⟨htu, le_rfl⟩ htu
  have hupos : 0 < u := ht.trans_le htu
  have hp1 : 0 < u ^ η := Real.rpow_pos_of_pos hupos _
  have hp2 : 0 < t ^ η := Real.rpow_pos_of_pos ht _
  simp only at key
  rw [Real.div_rpow hupos.le ht.le, div_mul_eq_mul_div, le_div_iff₀ hp2]
  linarith [key]

theorem metric_variation {gv rv : ℝ → ℝ} {t u η : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hflow : ∀ s ∈ Icc t u, HasDerivAt gv (-2 * rv s) s)
    (hdef : ∀ s ∈ Icc t u, |2 * s * rv s + gv s| ≤ η * gv s) :
    gv t / t ≤ (u / t) ^ η * (gv u / u) ∧ gv u / u ≤ (u / t) ^ η * (gv t / t) := by
  have hφ : ∀ s ∈ Icc t u, HasDerivAt (fun x => gv x / x)
      ((-2 * rv s * s - gv s) / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := (ht.trans_le hs.1).ne'
    have h := (hflow s hs).div (hasDerivAt_id' s) hs0
    convert h using 1
    ring
  have hbd : ∀ s ∈ Icc t u, |(-2 * rv s * s - gv s) / s ^ 2| ≤ η / s * (gv s / s) := by
    intro s hs
    have hspos : 0 < s := ht.trans_le hs.1
    have h1 := hdef s hs
    rw [abs_div, abs_of_pos (pow_pos hspos 2), div_le_iff₀ (pow_pos hspos 2)]
    have : |-2 * rv s * s - gv s| = |2 * s * rv s + gv s| := by
      rw [← abs_neg]; congr 1; ring
    rw [this]
    calc |2 * s * rv s + gv s| ≤ η * gv s := h1
      _ = η / s * (gv s / s) * s ^ 2 := by field_simp
  constructor
  · exact gronwall_log_lower ht htu hφ (fun s hs => by
      have := (abs_le.mp (hbd s hs)).1; linarith)
  · exact gronwall_log_upper ht htu hφ (fun s hs => by
      have := (abs_le.mp (hbd s hs)).2; linarith)

end DifferentialGeometry.Analysis.ODE


namespace DifferentialGeometry.Analysis.ODE

theorem exp_neg_mul_le_of_abs_deriv_le_mul {u u' : ℝ → ℝ} {a b K : ℝ}
    (hcont : ContinuousOn u (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hbound : ∀ t ∈ Set.Ioo a b, |u' t| ≤ K * u t) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Real.exp (-(K * (t - a))) * u a ≤ u t ∧
      u t ≤ Real.exp (K * (t - a)) * u a := by
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
  have hmain := DifferentialGeometry.Analysis.gronwall_integrating_factor
    (φ := u) (φ' := u') (A := fun _ : ℝ => K) (a := a) (b := t)
    ht.1 (hcont.mono hsub)
    (fun s hs => hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    continuousOn_const
    (fun s hs => hbound s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hint : (∫ s in a..t, K) = K * (t - a) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hint] at hmain
  constructor
  · have hcancel : Real.exp (-(K * (t - a))) * Real.exp (K * (t - a)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    calc
      Real.exp (-(K * (t - a))) * u a
          ≤ Real.exp (-(K * (t - a))) *
              (Real.exp (K * (t - a)) * u t) :=
            mul_le_mul_of_nonneg_left hmain.2 (Real.exp_pos _).le
      _ = u t := by rw [← mul_assoc, hcancel, one_mul]
  · exact hmain.1

end DifferentialGeometry.Analysis.ODE
