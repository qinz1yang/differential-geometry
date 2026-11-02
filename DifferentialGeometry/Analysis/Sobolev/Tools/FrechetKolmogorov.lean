import DifferentialGeometry.Analysis.Sobolev.Tools.ArzelaAscoli
import DifferentialGeometry.Analysis.Sobolev.Tools.Convolution
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Kernel
import DifferentialGeometry.Analysis.Integration.Jensen
import DifferentialGeometry.Analysis.Integration.Lp.Convergence
import DifferentialGeometry.Analysis.Integration.Lp.FrechetKolmogorov

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
lemma eLpNorm_translate_eq
    {p : ℝ≥0∞} {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume) (h : E) :
    eLpNorm (fun x => f (x - h)) p volume = eLpNorm f p volume := by
  have hMP : MeasurePreserving (fun x : E => x - h) volume volume := by
    have hMP_neg : MeasurePreserving (fun x : E => x + (-h)) volume volume :=
      measurePreserving_add_right volume (-h)
    have hEq : (fun x : E => x - h) = (fun x : E => x + (-h)) := by
      funext x; rw [sub_eq_add_neg]
    rw [hEq]
    exact hMP_neg
  exact eLpNorm_comp_measurePreserving hf hMP

theorem lintegral_pow_le_pow_lintegral_prob
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {pr : ℝ} (hpr_ge_one : 1 ≤ pr)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) :
    (∫⁻ s, g s ∂ν) ^ pr ≤ ∫⁻ s, (g s) ^ pr ∂ν := by
  exact DifferentialGeometry.Analysis.lintegral_rpow_le_lintegral_rpow_of_isProbabilityMeasure
    hpr_ge_one hg

omit [NeZero d] in
private lemma convolution_sub_eq_integral
    {η u : E → ℝ}
    (hη_cont : Continuous η) (hη_compact : HasCompactSupport η)
    (hη_int_eq_one : ∫ s, η s ∂(volume : Measure E) = 1)
    (hu_local : LocallyIntegrable u volume) (x : E) :
    (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x =
      ∫ s, η s • (u (x - s) - u x) ∂(volume : Measure E) := by
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport hη_compact
  have hCe : ConvolutionExistsAt η u x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hη_compact.convolutionExists_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hη_cont hu_local x
  have hint_etaUsmul :
      Integrable (fun s : E => η s • u (x - s)) volume := by
    refine hCe.congr ?_
    filter_upwards with s using by simp [ContinuousLinearMap.lsmul_apply]
  have hint_etaUx :
      Integrable (fun s : E => η s • u x) volume := hη_int.smul_const (u x)
  have h1 :
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
        ∫ s, η s • u (x - s) ∂volume := by
    simp [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply]
  have h2 : (∫ s, η s • u x ∂volume) = u x := by
    rw [show ∫ s, η s • u x ∂volume = (∫ s, η s ∂volume) • u x from
      integral_smul_const _ _]
    rw [hη_int_eq_one, one_smul]
  have hsub_eq :
      ∫ s, η s • (u (x - s) - u x) ∂volume =
        (∫ s, η s • u (x - s) ∂volume) - ∫ s, η s • u x ∂volume := by
    rw [← integral_sub hint_etaUsmul hint_etaUx]
    congr 1; funext s; rw [smul_sub]
  rw [h1, hsub_eq, h2]

omit [NeZero d] in
private lemma integrable_eta_smul_translate_sub
    {η u : E → ℝ}
    (hη_cont : Continuous η) (hη_compact : HasCompactSupport η)
    (hu_local : LocallyIntegrable u volume) (x : E) :
    Integrable (fun s : E => η s • (u (x - s) - u x)) volume := by
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport hη_compact
  have hCe : ConvolutionExistsAt η u x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hη_compact.convolutionExists_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hη_cont hu_local x
  have hint_etaUsmul :
      Integrable (fun s : E => η s • u (x - s)) volume := by
    refine hCe.congr ?_
    filter_upwards with s using by simp [ContinuousLinearMap.lsmul_apply]
  have hint_etaUx :
      Integrable (fun s : E => η s • u x) volume := hη_int.smul_const (u x)
  have heq :
      (fun s : E => η s • (u (x - s) - u x)) =
        (fun s : E => η s • u (x - s)) - (fun s : E => η s • u x) := by
    funext s; rw [smul_sub]; rfl
  rw [heq]
  exact hint_etaUsmul.sub hint_etaUx

omit [NeZero d] in
private lemma norm_eta_smul_eq_eta_mul_norm
    {η : E → ℝ} (hη_nonneg : ∀ y, 0 ≤ η y) (s : E) (r : ℝ) :
    ‖η s • r‖ = η s * ‖r‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη_nonneg s)]

omit [NeZero d] in
private lemma enorm_convolution_sub_le_lintegral
    {η u : E → ℝ}
    (hη_cont : Continuous η) (hη_compact : HasCompactSupport η)
    (hη_nonneg : ∀ y, 0 ≤ η y)
    (hη_int_eq_one : ∫ s, η s ∂(volume : Measure E) = 1)
    (hu_local : LocallyIntegrable u volume) (x : E) :
    (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ≤
      ∫⁻ s, ENNReal.ofReal (η s) * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume := by
  classical
  have hf_eq :=
    convolution_sub_eq_integral hη_cont hη_compact hη_int_eq_one hu_local x
  have hint_diff_vol :
      Integrable (fun s : E => η s • (u (x - s) - u x)) volume :=
    integrable_eta_smul_translate_sub hη_cont hη_compact hu_local x
  rw [hf_eq]
  have hReal_norm_le :
      ‖∫ s, η s • (u (x - s) - u x) ∂volume‖ ≤
        ∫ s, ‖η s • (u (x - s) - u x)‖ ∂volume :=
    norm_integral_le_integral_norm _
  have hReal_to_lint :
      ENNReal.ofReal (∫ s, ‖η s • (u (x - s) - u x)‖ ∂volume) =
        ∫⁻ s, ENNReal.ofReal (η s) * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_diff_vol.norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards with s
    rw [norm_eta_smul_eq_eta_mul_norm hη_nonneg s,
      ENNReal.ofReal_mul (hη_nonneg s)]
    congr 1
    rw [ofReal_norm]
  have hf_norm_e :
      (‖∫ s, η s • (u (x - s) - u x) ∂volume‖ₑ : ℝ≥0∞) ≤
        ENNReal.ofReal (∫ s, ‖η s • (u (x - s) - u x)‖ ∂volume) := by
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (?_ : |∫ s, η s • (u (x - s) - u x) ∂volume| ≤
      ‖∫ s, η s • (u (x - s) - u x) ∂volume‖).trans hReal_norm_le
    rw [Real.norm_eq_abs]
  exact hf_norm_e.trans (le_of_eq hReal_to_lint)

omit [NeZero d] in
theorem lintegral_rpow_convolution_sub_le_translationAverage
    {pr : ℝ} (hpr_ge_one : 1 ≤ pr)
    {η : E → ℝ}
    (hη_cont : Continuous η) (hη_compact : HasCompactSupport η)
    (hη_nonneg : ∀ y, 0 ≤ η y)
    (hη_int_eq_one : ∫ s, η s ∂(volume : Measure E) = 1)
    {u : E → ℝ}
    (hu_meas : Measurable u)
    (hu_local : LocallyIntegrable u volume) :
    ∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^
        pr ∂volume ≤
      ∫⁻ s, ENNReal.ofReal (η s) *
        (∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ∂volume := by
  classical
  have hpr_pos : 0 < pr := lt_of_lt_of_le zero_lt_one hpr_ge_one
  set ρ : E → ℝ≥0∞ := fun y => ENNReal.ofReal (η y) with hρ_def
  set ν : Measure E := volume.withDensity ρ with hν_def
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport hη_compact
  have hρ_meas : Measurable ρ := hη_cont.measurable.ennreal_ofReal
  have hρ_lt_top : ∀ᵐ y ∂volume, ρ y < ∞ := by
    filter_upwards with y; simp [ρ]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hη_int
      (Filter.Eventually.of_forall hη_nonneg), hη_int_eq_one]
    simp
  have hPt_e : ∀ x : E,
      (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ≤
        ∫⁻ s, ρ s * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume :=
    fun x =>
      enorm_convolution_sub_le_lintegral (d := d) hη_cont hη_compact hη_nonneg
        hη_int_eq_one hu_local x
  have hPt_e_pow : ∀ x : E,
      (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^ pr ≤
        (∫⁻ s, ρ s * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume) ^ pr := fun x =>
    ENNReal.rpow_le_rpow (hPt_e x) hpr_pos.le
  have hG_meas : ∀ x : E,
      AEMeasurable (fun s : E => (‖u (x - s) - u x‖ₑ : ℝ≥0∞)) ν := by
    intro x
    have h1 : Measurable (fun s : E => u (x - s) - u x) :=
      (hu_meas.comp (measurable_id.const_sub x)).sub measurable_const
    exact h1.enorm.aemeasurable
  have hPt_to_ν : ∀ x : E,
      ∫⁻ s, ρ s * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume =
        ∫⁻ s, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂ν := by
    intro x
    rw [hν_def]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume hρ_meas hρ_lt_top]
    rfl
  have hJensen_ν : ∀ x : E,
      (∫⁻ s, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂ν) ^ pr ≤
        ∫⁻ s, ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂ν :=
    fun x =>
      lintegral_pow_le_pow_lintegral_prob (ν := ν) hpr_ge_one (hG_meas x)
  have hPt_ν_to_vol : ∀ x : E,
      ∫⁻ s, ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂ν =
        ∫⁻ s, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume := by
    intro x
    rw [hν_def]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume hρ_meas hρ_lt_top]
    rfl
  have hOverall_pt : ∀ x : E,
      (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^ pr ≤
        ∫⁻ s, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume := by
    intro x
    refine (hPt_e_pow x).trans ?_
    rw [hPt_to_ν x]
    refine (hJensen_ν x).trans ?_
    rw [hPt_ν_to_vol x]
  have h_le_int : ∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^
        pr ∂volume ≤
      ∫⁻ x, ∫⁻ s, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards with x using hOverall_pt x
  refine h_le_int.trans ?_
  have hMeas_pair :
      Measurable (Function.uncurry fun (x : E) (s : E) =>
        ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr)) := by
    have h_sub : Measurable (fun p : E × E => p.1 - p.2) :=
      measurable_fst.sub measurable_snd
    have h_u_sub : Measurable (fun p : E × E => u (p.1 - p.2)) :=
      hu_meas.comp h_sub
    have h_u_first : Measurable (fun p : E × E => u p.1) :=
      hu_meas.comp measurable_fst
    have h_diff : Measurable (fun p : E × E => u (p.1 - p.2) - u p.1) :=
      h_u_sub.sub h_u_first
    have h_e : Measurable (fun p : E × E => (‖u (p.1 - p.2) - u p.1‖ₑ : ℝ≥0∞)) :=
      h_diff.enorm
    have h_e_pow : Measurable
        (fun p : E × E => ((‖u (p.1 - p.2) - u p.1‖ₑ : ℝ≥0∞) ^ pr)) :=
      h_e.pow_const pr
    have h_ρ_snd : Measurable (fun p : E × E => ρ p.2) :=
      hρ_meas.comp measurable_snd
    exact h_ρ_snd.mul h_e_pow
  have hSwap :
      ∫⁻ x, ∫⁻ s, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume ∂volume =
        ∫⁻ s, ∫⁻ x, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume ∂volume :=
    lintegral_lintegral_swap hMeas_pair.aemeasurable
  rw [hSwap]
  refine lintegral_mono_ae ?_
  filter_upwards with s
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit [NeZero d] in
theorem eLpNorm_convolution_sub_le_of_ae_translation_bound
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {η : E → ℝ}
    (hη_cont : Continuous η) (hη_compact : HasCompactSupport η)
    (hη_nonneg : ∀ y, 0 ≤ η y)
    (hη_int_eq_one : ∫ s, η s ∂(volume : Measure E) = 1)
    {u : E → ℝ}
    (hu_meas : Measurable u)
    (hu_local : LocallyIntegrable u volume)
    {T : ℝ≥0∞}
    (hT_le : ∀ᵐ s ∂(volume : Measure E),
      η s ≠ 0 → eLpNorm (fun x => u (x - s) - u x) p volume ≤ T) :
    eLpNorm
      (fun x => (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x)
      p volume ≤ T := by
  classical
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hp_one
    exact absurd hp_one (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0)
  set pr : ℝ := p.toReal with hpr_def
  have hpr_pos : 0 < pr := ENNReal.toReal_pos hp_ne hp_top
  have hpr_ge_one : 1 ≤ pr := by
    have := ENNReal.toReal_mono hp_top hp_one
    simpa using this
  have hp_eq : p = ENNReal.ofReal pr := by
    rw [hpr_def]
    exact (ENNReal.ofReal_toReal hp_top).symm
  have hp0_pr : ENNReal.ofReal pr ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpr_pos).ne'
  have hp_top_pr : ENNReal.ofReal pr ≠ ∞ := ENNReal.ofReal_ne_top
  have hpr_toReal : (ENNReal.ofReal pr).toReal = pr :=
    ENNReal.toReal_ofReal hpr_pos.le
  have hpr_inv_nn : 0 ≤ 1 / pr := by positivity
  have hconv_meas : AEStronglyMeasurable
      (fun x => (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x) volume :=
    (hη_compact.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hη_cont hu_local).aestronglyMeasurable.sub
        hu_meas.aestronglyMeasurable
  have hLHS_eq :
      eLpNorm (fun x =>
          (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x)
        p volume =
        (∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞)
            ^ pr ∂volume) ^ (1 / pr) := by
    rw [hp_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0_pr hp_top_pr hconv_meas]
    simp [hpr_toReal]
  rw [hLHS_eq]
  have hcore := lintegral_rpow_convolution_sub_le_translationAverage hpr_ge_one
      hη_cont hη_compact hη_nonneg hη_int_eq_one hu_meas hu_local
  have hT_pow : ∀ᵐ s ∂(volume : Measure E),
      η s ≠ 0 →
        ∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume ≤ T ^ pr := by
    filter_upwards [hT_le] with s hT_s hηs_ne_zero
    have h := hT_s hηs_ne_zero
    have htranslate_meas : AEStronglyMeasurable (fun x => u (x - s) - u x) volume :=
      ((hu_meas.comp (measurable_id.sub_const s)).sub hu_meas).aestronglyMeasurable
    have h_eq :
        eLpNorm (fun x => u (x - s) - u x) p volume =
          (∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ^ (1 / pr) := by
      rw [hp_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0_pr hp_top_pr
        htranslate_meas]
      simp [hpr_toReal]
    rw [h_eq] at h
    have hraise : ((∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ^ (1 / pr)) ^ pr ≤
        T ^ pr :=
      ENNReal.rpow_le_rpow h hpr_pos.le
    rw [← ENNReal.rpow_mul] at hraise
    rw [show (1 / pr) * pr = 1 by field_simp, ENNReal.rpow_one] at hraise
    exact hraise
  have hOuter :
      ∫⁻ s, ENNReal.ofReal (η s) *
        (∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ∂volume ≤
        T ^ pr * ∫⁻ s, ENNReal.ofReal (η s) ∂volume := by
    have h1 :
        ∫⁻ s, ENNReal.ofReal (η s) *
          (∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ∂volume ≤
          ∫⁻ s, ENNReal.ofReal (η s) * (T ^ pr) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [hT_pow] with s hT_pow_s
      by_cases hηs : η s = 0
      · simp [hηs]
      · have h := hT_pow_s hηs
        gcongr
    have hpull :
        ∫⁻ s, ENNReal.ofReal (η s) * (T ^ pr) ∂volume =
          T ^ pr * ∫⁻ s, ENNReal.ofReal (η s) ∂volume := by
      rw [lintegral_mul_const'']
      · ring
      · exact hη_cont.measurable.ennreal_ofReal.aemeasurable
    exact h1.trans (le_of_eq hpull)
  have hη_int_lint : ∫⁻ s, ENNReal.ofReal (η s) ∂volume = 1 := by
    have hη_int : Integrable η volume :=
      hη_cont.integrable_of_hasCompactSupport hη_compact
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hη_int
      (Filter.Eventually.of_forall hη_nonneg)]
    rw [hη_int_eq_one]
    simp
  rw [hη_int_lint, mul_one] at hOuter
  have h_inner_bound :
      ∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^ pr
        ∂volume ≤ T ^ pr :=
    hcore.trans hOuter
  have hraise :
      (∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^ pr
        ∂volume) ^ (1 / pr) ≤ (T ^ pr) ^ (1 / pr) :=
    ENNReal.rpow_le_rpow h_inner_bound hpr_inv_nn
  refine hraise.trans ?_
  rw [← ENNReal.rpow_mul]
  rw [show pr * (1 / pr) = 1 by field_simp, ENNReal.rpow_one]

omit [NeZero d] in
private lemma memLp_of_continuous_of_support_subset
    {p : ℝ≥0∞}
    {K : Set E} (hK_compact : IsCompact K)
    {g : E → ℝ} (hg_cont : Continuous g)
    (hg_support : ∀ x, x ∉ K → g x = 0) :
    MemLp g p volume := by
  have hg_compact : HasCompactSupport g := by
    refine HasCompactSupport.intro hK_compact (fun x hx => ?_)
    exact hg_support x hx
  exact hg_cont.memLp_of_hasCompactSupport (μ := volume) hg_compact

omit [NeZero d] in
lemma volume_lt_top_of_compact
    {K : Set E} (hK_compact : IsCompact K) :
    (volume : Measure E) K < ∞ :=
  hK_compact.measure_lt_top

omit [NeZero d] in
theorem tendsto_lp_of_tendstoUniformlyOn_compact
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : Set E} (hK_compact : IsCompact K)
    {g : ℕ → E → ℝ}
    {g_lim : E → ℝ}
    (hg_cont : ∀ n, Continuous (g n))
    (hg_lim_cont : Continuous g_lim)
    (hg_support : ∀ n, ∀ x, x ∉ K → g n x = 0)
    (hg_lim_support : ∀ x, x ∉ K → g_lim x = 0)
    (hg_uniform : TendstoUniformlyOn g g_lim Filter.atTop K) :
    Filter.Tendsto
      (fun k => eLpNorm (fun x => g k x - g_lim x) p volume) Filter.atTop (𝓝 0) := by
  exact DifferentialGeometry.Analysis.tendsto_eLpNorm_of_tendstoUniformlyOn_of_support_subset
    hp_one hp_top hK_compact.isClosed.measurableSet hK_compact.measure_lt_top
    hg_cont hg_lim_cont hg_support hg_lim_support hg_uniform

omit [NeZero d] in
private lemma integrable_of_memLp_compactSupport
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {K : Set E} (hK_compact : IsCompact K)
    {u : E → ℝ} (hu_memLp : MemLp u p volume)
    (hu_support : ∀ x, x ∉ K → u x = 0) :
    Integrable u volume := by
  classical
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hK_vol : volume K ≠ ∞ := hK_compact.measure_lt_top.ne
  have hu_memLp_one : MemLp u 1 volume :=
    hu_memLp.mono_exponent_of_measure_support_ne_top hu_support hK_vol hp_one
  exact (memLp_one_iff_integrable.mp hu_memLp_one)

omit [NeZero d] in
private lemma convolution_support_subset_cthickening
    {ε : ℝ} (_hε : 0 ≤ ε)
    {K : Set E} {u η : E → ℝ}
    (hu_support : ∀ x, x ∉ K → u x = 0)
    (hη_support : Function.support η ⊆ Metric.closedBall (0 : E) ε) (x : E)
    (hx : x ∉ Metric.cthickening ε K) :
    (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x = 0 := by
  classical
  rw [convolution_def]
  have h_zero_integrand : ∀ t : E, (ContinuousLinearMap.lsmul ℝ ℝ) (u t) (η (x - t)) = 0 := by
    intro t
    by_cases hut : u t = 0
    · simp [hut]
    by_cases hη_xmt : η (x - t) = 0
    · simp [hη_xmt]
    exfalso
    have ht_K : t ∈ K := by
      by_contra h
      exact hut (hu_support t h)
    have h_xmt_support : (x - t) ∈ Function.support η := Function.mem_support.mpr hη_xmt
    have h_ht : (x - t) ∈ Metric.closedBall (0 : E) ε := hη_support h_xmt_support
    have h_dist : dist x t ≤ ε := by
      have hmem : (x - t) ∈ Metric.closedBall (0 : E) ε := h_ht
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      rwa [dist_eq_norm]
    have h_in_cthickening : x ∈ Metric.cthickening ε K :=
      Metric.mem_cthickening_of_dist_le x t ε K ht_K h_dist
    exact hx h_in_cthickening
  simp [h_zero_integrand]

omit [NeZero d] in
private lemma cauchy_lp_of_uniformly_cauchy_on_compact_support
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : Set E} (hK_compact : IsCompact K)
    {g : ℕ → E → ℝ}
    (hg_cont : ∀ n, Continuous (g n))
    (hg_support : ∀ n, ∀ x, x ∉ K → g n x = 0)
    (hg_uCauchy : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ l ≥ J, ∀ x ∈ K,
      dist (g j x) (g l x) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ l ≥ J,
      eLpNorm (fun x => g j x - g l x) p volume ≤ ENNReal.ofReal ε := by
  classical
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hp_one
    exact absurd hp_one (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0)
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hK_vol_lt_top : (volume : Measure E) K < ∞ := hK_compact.measure_lt_top
  set vK : ℝ≥0∞ := (volume : Measure E) K with hvK_def
  have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp_top
  have hp_inv_nn : 0 ≤ p.toReal⁻¹ := inv_nonneg.mpr hp_toReal_pos.le
  set M : ℝ≥0∞ := vK ^ (p.toReal⁻¹) with hM_def
  have hM_lt_top : M < ∞ := ENNReal.rpow_lt_top_of_nonneg hp_inv_nn hK_vol_lt_top.ne
  have h_eLp_le : ∀ j l, ∀ η : ℝ, 0 < η →
      (∀ x, ‖g j x - g l x‖ ≤ η) →
        eLpNorm (fun x => g j x - g l x) p volume ≤ M * ENNReal.ofReal η := by
    intro j l η hη hbnd
    have h_diff_support : ∀ x, x ∉ K → g j x - g l x = 0 := by
      intro x hx
      rw [hg_support j x hx, hg_support l x hx, sub_zero]
    have h_indicator : (fun x => g j x - g l x) =
        K.indicator (fun x => g j x - g l x) := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, h_diff_support x hx]
    rw [h_indicator, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas]
    have hbnd_ae : ∀ᵐ x ∂(volume.restrict K), ‖g j x - g l x‖ ≤ η :=
      Filter.Eventually.of_forall hbnd
    have h_le := eLpNorm_le_of_ae_bound (μ := volume.restrict K) (p := p)
      ((hg_cont j).sub (hg_cont l)).aestronglyMeasurable hbnd_ae
    have h_univ : (volume.restrict K) Set.univ = vK := by
      rw [hvK_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [h_univ] at h_le
    exact h_le
  intro ε hε
  by_cases hM_zero : M = 0
  · rcases hg_uCauchy 1 (by norm_num) with ⟨J, hJ⟩
    refine ⟨J, fun j hj l hl => ?_⟩
    have hbnd : ∀ x, ‖g j x - g l x‖ ≤ 1 := by
      intro x
      by_cases hx : x ∈ K
      · have hd := hJ j hj l hl x hx
        rw [Real.dist_eq] at hd
        rw [Real.norm_eq_abs]
        exact hd.le
      · rw [hg_support j x hx, hg_support l x hx, sub_zero, norm_zero]
        norm_num
    have h := h_eLp_le j l 1 (by norm_num) hbnd
    rw [hM_zero, zero_mul] at h
    exact h.trans bot_le
  · have hM_pos : 0 < M := pos_iff_ne_zero.mpr hM_zero
    have hε_e_pos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    set ε_e : ℝ≥0∞ := ENNReal.ofReal ε / M with hε_e_def
    have hε_e_pos' : 0 < ε_e := ENNReal.div_pos hε_e_pos.ne' hM_lt_top.ne
    have hε_e_lt_top : ε_e < ∞ :=
      ENNReal.div_lt_top ENNReal.ofReal_ne_top hM_zero
    set η_real : ℝ := ε_e.toReal with hη_real_def
    have hη_real_pos : 0 < η_real := ENNReal.toReal_pos hε_e_pos'.ne' hε_e_lt_top.ne
    have h_M_eta : M * ENNReal.ofReal η_real = ENNReal.ofReal ε := by
      rw [hη_real_def, ENNReal.ofReal_toReal hε_e_lt_top.ne]
      rw [hε_e_def, ENNReal.mul_div_cancel hM_zero hM_lt_top.ne]
    rcases hg_uCauchy η_real hη_real_pos with ⟨J, hJ⟩
    refine ⟨J, fun j hj l hl => ?_⟩
    have hbnd : ∀ x, ‖g j x - g l x‖ ≤ η_real := by
      intro x
      by_cases hx : x ∈ K
      · have hd := hJ j hj l hl x hx
        rw [Real.dist_eq] at hd
        rw [Real.norm_eq_abs]
        exact hd.le
      · rw [hg_support j x hx, hg_support l x hx, sub_zero, norm_zero]
        exact hη_real_pos.le
    have h := h_eLp_le j l η_real hη_real_pos hbnd
    rw [h_M_eta] at h
    exact h

omit [NeZero d] in
private lemma lintegral_of_nonneg_eta_eq_one
    {η : E → ℝ}
    (hη_cont : Continuous η) (hη_compact : HasCompactSupport η)
    (hη_nonneg : ∀ y, 0 ≤ η y)
    (hη_int_eq_one : ∫ s, η s ∂(volume : Measure E) = 1) :
    ∫⁻ s, ENNReal.ofReal (η s) ∂(volume : Measure E) = 1 := by
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport hη_compact
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hη_int
    (Filter.Eventually.of_forall hη_nonneg)]
  rw [hη_int_eq_one]
  simp

omit [NeZero d] in
theorem tendsto_subseq_of_uniform_translation_in_Lp
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : Set E} (hK_compact : IsCompact K)
    {u : ℕ → E → ℝ}
    (hu_mem : ∀ n, MeasureTheory.MemLp (u n) p volume)
    (hu_support : ∀ n, ∀ x, x ∉ K → u n x = 0)
    {R : ℝ}
    (hu_bdd : ∀ n, eLpNorm (u n) p volume ≤ ENNReal.ofReal R)
    (hu_translation :
      ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ h : E,
        ‖h‖ < δ →
        eLpNorm (fun x => u n (x - h) - u n x) p volume ≤ ENNReal.ofReal ε) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (u_lim : E → ℝ),
        MeasureTheory.MemLp u_lim p volume ∧
        Filter.Tendsto
          (fun k => eLpNorm (fun x => u (φ k) x - u_lim x) p volume)
          Filter.atTop (𝓝 0) := by
  exact DifferentialGeometry.Analysis.exists_strictMono_tendsto_eLpNorm_of_uniform_translation
    (μ := volume) hp_one hp_top hK_compact hu_mem hu_support hu_bdd hu_translation

end DifferentialGeometry.Analysis.Sobolev
