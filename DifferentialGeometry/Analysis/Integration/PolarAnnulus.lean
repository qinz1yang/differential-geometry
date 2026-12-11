module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import DifferentialGeometry.Analysis.Integration.Polar

public section
section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis

theorem ae_comp_polarCoord_symm {P : ℂ → Prop} (hP : ∀ᵐ z : ℂ, P z) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict polarCoord.target,
      P (Complex.polarCoord.symm p) := by
  let N := toMeasurable volume {z : ℂ | ¬ P z}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : volume N = 0 := by
    rw [show N = toMeasurable volume {z : ℂ | ¬ P z} from rfl, measure_toMeasurable]
    exact ae_iff.mp hP
  let f : ℂ → ℝ≥0∞ := N.indicator (fun _ => 1)
  have hfm : Measurable f := measurable_const.indicator hNm
  have hpolar : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hfm.comp hpolar.measurable)
  have hzero : (∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p)) = 0 := by
    rw [show (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p)) =
      (fun p => ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p)) from rfl,
      Complex.lintegral_comp_polarCoord_symm]
    exact (lintegral_indicator_one hNm).trans hN
  have hae := (lintegral_eq_zero_iff hmeas).mp hzero
  filter_upwards [hae, self_mem_ae_restrict polarCoord.open_target.measurableSet] with p hp hpt
  have hpos : ENNReal.ofReal p.1 ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hpt.1)
  have hfzero : f (Complex.polarCoord.symm p) = 0 :=
    (mul_eq_zero.mp hp).resolve_left hpos
  by_contra hbad
  have hmem : Complex.polarCoord.symm p ∈ N :=
    subset_toMeasurable volume {z : ℂ | ¬ P z} hbad
  simp only [f, indicator_of_mem hmem, one_ne_zero] at hfzero

theorem ae_ae_comp_circleMap {P : ℂ → Prop} (hP : ∀ᵐ z : ℂ, P z) :
    ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ θ ∂volume.restrict (Icc (-Real.pi) Real.pi),
      P (circleMap 0 ρ θ) := by
  have hbase := ae_comp_polarCoord_symm hP
  change (∀ᵐ x : ℝ × ℝ ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi),
      P (Complex.polarCoord.symm x)) at hbase
  have hae : ∀ᵐ x : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi)), P (Complex.polarCoord.symm x) := by
    simpa only [Measure.prod_restrict, Measure.volume_eq_prod] using hbase
  have hslices := Measure.ae_ae_of_ae_prod hae
  filter_upwards [hslices] with ρ hρ
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hρ
  simpa only [Complex.polarCoord_symm_apply, circleMap_zero,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin] using hρ

theorem _root_.LipschitzWith.ae_ae_differentiableAt_circleMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℂ → E} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ θ ∂volume.restrict (Icc (-Real.pi) Real.pi),
      DifferentiableAt ℝ f (circleMap 0 ρ θ) :=
  ae_ae_comp_circleMap hf.ae_differentiableAt

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter

open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem ae_ae_comp_polarCoord_symm {P : ℂ → Prop} (hP : ∀ᵐ z ∂volume, P z)
    {r R : ℝ} (hr : 0 < r) :
    ∀ᵐ ρ ∂volume.restrict (Icc r R),
      ∀ᵐ θ ∂volume.restrict (Icc (-Real.pi) Real.pi),
        P (Complex.polarCoord.symm (ρ, θ)) := by
  have hs : Icc r R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    exact ⟨hr.trans_le hρ.1, hθ⟩
  have h := ae_restrict_of_ae_restrict_of_subset hs (ae_comp_polarCoord_symm hP)
  have heq : Icc r R ×ˢ Ioo (-Real.pi) Real.pi =ᵐ[volume]
      Icc r R ×ˢ Icc (-Real.pi) Real.pi := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq EventuallyEqSet.rfl Ioo_ae_eq_Icc
  rw [Measure.restrict_congr_set heq, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact Measure.ae_ae_of_ae_prod h

end DifferentialGeometry.Analysis

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

theorem ae_ae_comp_circleMap_normalized {P : ℂ → Prop} (hP : ∀ᵐ z ∂volume, P z)
    {r R : ℝ} (hr : 0 < r) :
    ∀ᵐ ρ ∂volume.restrict (Icc r R), ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      P (circleMap 0 ρ (2 * Real.pi * t - Real.pi)) := by
  have hq : MeasureTheory.QuasiMeasurePreserving (fun t : ℝ => 2 * Real.pi * t - Real.pi)
      volume volume := by
    simpa only [Function.comp_def, smul_eq_mul, sub_eq_add_neg] using
      ((measurePreserving_add_right volume (-Real.pi)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume (show 2 * Real.pi ≠ 0 by positivity)))
  have hqr := hq.restrict (s := Icc (0 : ℝ) 1) (t := Icc (-Real.pi) Real.pi) (by
    intro t ht
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2])
  filter_upwards [ae_ae_comp_polarCoord_symm hP hr] with ρ hρ
  have h := hqr.ae hρ
  have hp (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simpa only [hp] using h

end DifferentialGeometry.Analysis

end

end

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem integral_annulus_eq_polar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {r R : ℝ} (hr : 0 < r) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f z) =
      ∫ p in Icc (r, -Real.pi) (R, Real.pi),
        p.1 • f (Complex.polarCoord.symm p) := by
  have hs : MeasurableSet (Icc r R) := measurableSet_Icc
  have hs0 : Icc r R ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hr hx.1
  rw [integral_radial_set_eq_integral_polar f hs hs0]
  rw [← Icc_prod_Icc]
  apply setIntegral_congr_set
  exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl
    (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))

end DifferentialGeometry.Analysis

end

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem integral_Icc_comp_circle_parameter (g : ℝ → ℝ) :
    (∫ θ in Icc (-Real.pi) Real.pi, g θ) =
      (2 * Real.pi) * ∫ t in Icc (0 : ℝ) 1, g (2 * Real.pi * t - Real.pi) := by
  have h := intervalIntegral.smul_integral_comp_mul_sub (a := 0) (b := 1)
    g (2 * Real.pi) Real.pi
  have hπ : 2 * Real.pi * 1 - Real.pi = Real.pi := by ring
  simp only [mul_zero, zero_sub, hπ, smul_eq_mul] at h
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  exact h.symm

theorem integral_annulus_eq_integral_normalized_polar
    (f : ℂ → ℝ) {r R : ℝ} (hr : 0 < r)
    (hraw : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p))
      (Icc r R ×ˢ Icc (-Real.pi) Real.pi))
    (hnorm : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 * f (Complex.polarCoord.symm (p.1, 2 * Real.pi * p.2 - Real.pi)))
      (Icc r R ×ˢ Icc (0 : ℝ) 1)) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f z) =
      (2 * Real.pi) * ∫ p in Icc r R ×ˢ Icc (0 : ℝ) 1,
        p.1 * f (Complex.polarCoord.symm (p.1, 2 * Real.pi * p.2 - Real.pi)) := by
  rw [integral_annulus_eq_polar f hr]
  simp only [smul_eq_mul]
  rw [← Icc_prod_Icc]
  rw [Measure.volume_eq_prod] at ⊢ hraw hnorm
  rw [setIntegral_prod _ hraw, setIntegral_prod _ hnorm]
  simp_rw [integral_const_mul, integral_Icc_comp_circle_parameter]
  rw [← integral_const_mul]
  congr 1
  funext ρ
  ring

private theorem integrableOn_mul_comp_polarCoord_of_bounded
    {f : ℂ → ℝ} (hf : Measurable f) {r R B : ℝ} (hr : 0 < r)
    (hbound : ∀ z, ‖z‖ ∈ Icc r R → ‖f z‖ ≤ B)
    {s : Set ℝ} (hs : IsCompact s) (θ : ℝ × ℝ → ℝ) (hθ : Measurable θ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm (p.1, θ p)))
      (Icc r R ×ˢ s) := by
  have hp : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm (p.1, θ p)) := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm (p.1, θ p))) :=
    measurable_fst.mul (hf.comp hp)
  apply IntegrableOn.of_bound ((isCompact_Icc.prod hs).measure_lt_top)
    hm.aestronglyMeasurable (|R| * max B 0)
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod hs.measurableSet)] with p hp
  have hρ : 0 ≤ p.1 := hr.le.trans hp.1.1
  have hz : ‖Complex.polarCoord.symm (p.1, θ p)‖ ∈ Icc r R := by
    simpa only [Complex.norm_polarCoord_symm, abs_of_nonneg hρ] using hp.1
  have hρR : ‖p.1‖ ≤ |R| := by
    rw [Real.norm_eq_abs, abs_of_nonneg hρ]
    exact hp.1.2.trans (le_abs_self R)
  rw [norm_mul]
  exact mul_le_mul hρR ((hbound _ hz).trans (le_max_left B 0)) (norm_nonneg _) (abs_nonneg R)

theorem integrableOn_mul_comp_normalized_polar_of_bounded
    {f : ℂ → ℝ} (hf : Measurable f) {r R B : ℝ} (hr : 0 < r)
    (hbound : ∀ z, ‖z‖ ∈ Icc r R → ‖f z‖ ≤ B) :
    IntegrableOn (fun p : ℝ × ℝ =>
      p.1 * f (Complex.polarCoord.symm (p.1, 2 * Real.pi * p.2 - Real.pi)))
      (Icc r R ×ˢ Icc (0 : ℝ) 1) :=
  integrableOn_mul_comp_polarCoord_of_bounded hf hr hbound isCompact_Icc _ (by fun_prop)

theorem integral_annulus_eq_integral_normalized_polar_of_bounded
    {f : ℂ → ℝ} (hf : Measurable f) {r R B : ℝ} (hr : 0 < r)
    (hbound : ∀ z, ‖z‖ ∈ Icc r R → ‖f z‖ ≤ B) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f z) =
      (2 * Real.pi) * ∫ p in Icc r R ×ˢ Icc (0 : ℝ) 1,
        p.1 * f (Complex.polarCoord.symm (p.1, 2 * Real.pi * p.2 - Real.pi)) := by
  apply integral_annulus_eq_integral_normalized_polar f hr
  · exact integrableOn_mul_comp_polarCoord_of_bounded hf hr hbound isCompact_Icc
      Prod.snd measurable_snd
  · exact integrableOn_mul_comp_normalized_polar_of_bounded hf hr hbound

end DifferentialGeometry.Analysis

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem polarCoord_symm_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

private theorem continuous_circle_parameter :
    Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 (2 * Real.pi * p.2 - Real.pi)) := by
  unfold circleMap
  fun_prop

private theorem integrableOn_circle_parameter (g : ℂ → ℝ) (hg : Continuous g)
    (r R : ℝ) :
    Integrable (fun p : ℝ × ℝ => g (circleMap 0 p.1 (2 * Real.pi * p.2 - Real.pi)))
      ((volume.restrict (Icc r R)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact (hg.comp continuous_circle_parameter).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem integrableOn_integral_circleMap (g : ℂ → ℝ) (hg : Continuous g) (r R : ℝ) :
    IntegrableOn (fun ρ => ∫ t in Icc (0 : ℝ) 1,
      g (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) (Icc r R) :=
  (integrableOn_circle_parameter g hg r R).integral_prod_left

theorem integral_annulus_eq_integral_circleMap (g : ℂ → ℝ) (hg : Continuous g)
    {r R : ℝ} (hr : 0 < r) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, g z) =
      (2 * Real.pi) * ∫ ρ in Icc r R, ρ * ∫ t in Icc (0 : ℝ) 1,
        g (circleMap 0 ρ (2 * Real.pi * t - Real.pi)) := by
  have hc : Continuous (fun p : ℝ × ℝ => p.1 * g (circleMap 0 p.1 p.2)) := by
    apply continuous_fst.mul
    apply hg.comp
    unfold circleMap
    fun_prop
  have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (circleMap 0 p.1 p.2))
      (Icc r R ×ˢ Icc (-Real.pi) Real.pi) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_annulus_eq_polar g hr]
  simp_rw [polarCoord_symm_eq_circleMap, smul_eq_mul]
  rw [← Icc_prod_Icc, Measure.volume_eq_prod, setIntegral_prod _ hi]
  simp_rw [integral_const_mul, integral_Icc_comp_circle_parameter]
  rw [← integral_const_mul]
  congr 1
  funext ρ
  ring

theorem integral_circleMap_norm_sq_radial_le
    {F : Type*} [SeminormedAddCommGroup F] {f : ℂ → F} (hf : Continuous f)
    {r R : ℝ} (hr : 0 < r) :
    (∫ ρ in Icc r R, ∫ t in Icc (0 : ℝ) 1,
      ‖f (circleMap 0 ρ (2 * Real.pi * t - Real.pi))‖ ^ 2) ≤
      (2 * Real.pi * r)⁻¹ * ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖f z‖ ^ 2 := by
  let M : ℝ → ℝ := fun ρ => ∫ t in Icc (0 : ℝ) 1,
    ‖f (circleMap 0 ρ (2 * Real.pi * t - Real.pi))‖ ^ 2
  have hM : IntegrableOn M (Icc r R) :=
    integrableOn_integral_circleMap (fun z => ‖f z‖ ^ 2) (hf.norm.pow 2) r R
  have hρM : IntegrableOn (fun ρ => ρ * M ρ) (Icc r R) := by
    have hc : Continuous (fun p : ℝ × ℝ => p.1 *
        ‖f (circleMap 0 p.1 (2 * Real.pi * p.2 - Real.pi))‖ ^ 2) :=
      continuous_fst.mul ((hf.comp continuous_circle_parameter).norm.pow 2)
    have hi : Integrable (fun p : ℝ × ℝ => p.1 *
        ‖f (circleMap 0 p.1 (2 * Real.pi * p.2 - Real.pi))‖ ^ 2)
        ((volume.restrict (Icc r R)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    simpa only [IntegrableOn, integral_const_mul, M] using hi.integral_prod_left
  have hMnonneg (ρ : ℝ) : 0 ≤ M ρ := integral_nonneg fun _ => sq_nonneg _
  have hle : r * (∫ ρ in Icc r R, M ρ) ≤ ∫ ρ in Icc r R, ρ * M ρ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hM.const_mul r) hρM measurableSet_Icc
      (fun ρ hρ => mul_le_mul_of_nonneg_right hρ.1 (hMnonneg ρ))
  have heq := integral_annulus_eq_integral_circleMap (fun z => ‖f z‖ ^ 2) (hf.norm.pow 2) (R := R) hr
  change (∫ ρ in Icc r R, M ρ) ≤ _
  rw [heq]
  have hpos : 0 < 2 * Real.pi * r := by positivity
  have hscaled :
      (2 * Real.pi * r) * (∫ ρ in Icc r R, M ρ) ≤
        (2 * Real.pi * r) * ((2 * Real.pi * r)⁻¹ *
          ((2 * Real.pi) * ∫ ρ in Icc r R, ρ * M ρ)) := by
    calc
      (2 * Real.pi * r) * (∫ ρ in Icc r R, M ρ) =
          (2 * Real.pi) * (r * ∫ ρ in Icc r R, M ρ) := by ring
      _ ≤ (2 * Real.pi) * ∫ ρ in Icc r R, ρ * M ρ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  nlinarith

theorem tendsto_integral_circleMap_norm_sq_radial_zero
    {F : Type*} [SeminormedAddCommGroup F] {f : ℕ → ℂ → F}
    (hf : ∀ n, Continuous (f n)) {r R : ℝ} (hr : 0 < r)
    (hlim : Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖f n z‖ ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ρ in Icc r R, ∫ t in Icc (0 : ℝ) 1,
      ‖f n (circleMap 0 ρ (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => integral_circleMap_norm_sq_radial_le (hf n) hr)
  simpa only [mul_zero] using hlim.const_mul (2 * Real.pi * r)⁻¹

end DifferentialGeometry.Analysis

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

private theorem integral_annulus_eq_integral_circleMap_of_integrable
    (g : ℂ → ℝ) {r R : ℝ} (hr : 0 < r)
    (hi : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (circleMap 0 p.1 p.2))
      (Icc r R ×ˢ Icc (-Real.pi) Real.pi) (volume.prod volume)) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, g z) =
      (2 * Real.pi) * ∫ ρ in Icc r R, ρ * ∫ t in Icc (0 : ℝ) 1,
        g (circleMap 0 ρ (2 * Real.pi * t - Real.pi)) := by
  have hp (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  rw [integral_annulus_eq_polar g hr]
  simp_rw [hp, smul_eq_mul]
  rw [← Icc_prod_Icc, Measure.volume_eq_prod, setIntegral_prod _ hi]
  simp_rw [integral_const_mul, integral_Icc_comp_circle_parameter]
  rw [← integral_const_mul]
  congr 1
  funext ρ
  ring

private theorem norm_deriv_comp_circleMap_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℂ → F}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ)
    (hu : DifferentiableAt ℝ u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) :
    ‖deriv (fun t => u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) t‖ ≤
      ‖fderiv ℝ u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))‖ * (2 * Real.pi * ρ) := by
  have hθ : HasDerivAt (fun t : ℝ => 2 * Real.pi * t - Real.pi) (2 * Real.pi) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi
  have hc := (hasDerivAt_circleMap 0 ρ (2 * Real.pi * t - Real.pi)).scomp t hθ
  have hchain := hu.hasFDerivAt.comp_hasDerivAt t hc
  rw [show deriv (fun t => u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) t =
      fderiv ℝ u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))
        ((2 * Real.pi) • (circleMap 0 ρ (2 * Real.pi * t - Real.pi) * Complex.I)) from
    hchain.deriv]
  calc
    _ ≤ ‖fderiv ℝ u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))‖ *
        ‖(2 * Real.pi) • (circleMap 0 ρ (2 * Real.pi * t - Real.pi) * Complex.I)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = _ := by
      simp [abs_of_nonneg hρ, abs_of_pos Real.pi_pos]

private theorem integrableOn_and_integral_norm_sq_deriv_circleMap_radial_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : ℂ → F} {C : ℝ≥0} (hu : LipschitzWith C u) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    IntegrableOn (fun ρ => ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) t‖ ^ 2) (Icc r R) ∧
    (∫ ρ in Icc r R, ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) t‖ ^ 2) ≤
      (2 * Real.pi * R) * ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ u z‖ ^ 2 := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let μ : Measure ℝ := volume.restrict (Icc r R)
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let q : ℝ × ℝ → ℝ := fun p =>
    ‖deriv (fun t => u (circleMap 0 p.1 (2 * Real.pi * t - Real.pi))) p.2‖ ^ 2
  let b : ℝ × ℝ → ℝ := fun p => (2 * Real.pi) * p.1 *
    ‖fderiv ℝ u (circleMap 0 p.1 (2 * Real.pi * p.2 - Real.pi))‖ ^ 2
  have hR : 0 < R := hr.trans_le hrR
  have hqmeas : Measurable q :=
    (stronglyMeasurable_deriv_with_param
      (f := fun ρ t => u (circleMap 0 ρ (2 * Real.pi * t - Real.pi)))
      (hu.continuous.comp continuous_circle_parameter)).norm.measurable.pow_const 2
  have hbmeas : Measurable b := by
    apply Measurable.mul
    · exact measurable_const.mul measurable_fst
    · exact ((measurable_fderiv ℝ u).comp continuous_circle_parameter.measurable).norm.pow_const 2
  have hdiff : ∀ᵐ ρ ∂μ, ∀ᵐ t ∂ν,
      DifferentiableAt ℝ u (circleMap 0 ρ (2 * Real.pi * t - Real.pi)) :=
    ae_ae_comp_circleMap_normalized (hu.ae_differentiableAt (μ := volume)) hr
  have hqboundAA : ∀ᵐ ρ ∂μ, ∀ᵐ t ∂ν, ‖q (ρ, t)‖ ≤ ((C : ℝ) * (2 * Real.pi * R)) ^ 2 := by
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Icc] with ρ hρ hρmem
    filter_upwards [hρ] with t ht
    have hρ0 : 0 ≤ ρ := hr.le.trans hρmem.1
    have hd := norm_deriv_comp_circleMap_le hρ0 t ht
    have hnorm := norm_fderiv_le_of_lipschitz ℝ (x₀ := circleMap 0 ρ
      (2 * Real.pi * t - Real.pi)) hu
    have hρR : 2 * Real.pi * ρ ≤ 2 * Real.pi * R := by nlinarith [Real.pi_pos, hρmem.2]
    have hle : ‖deriv (fun t => u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) t‖ ≤
        (C : ℝ) * (2 * Real.pi * R) :=
      hd.trans (mul_le_mul hnorm hρR (by positivity) C.coe_nonneg)
    simpa only [q, norm_pow, norm_norm] using
      pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hqbound : ∀ᵐ p ∂μ.prod ν, ‖q p‖ ≤ ((C : ℝ) * (2 * Real.pi * R)) ^ 2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le hqmeas.norm measurable_const)).mpr
      hqboundAA
  have hqi : Integrable q (μ.prod ν) :=
    Integrable.of_bound hqmeas.aestronglyMeasurable _ hqbound
  have hbi : Integrable b (μ.prod ν) := by
    apply Integrable.of_bound hbmeas.aestronglyMeasurable ((2 * Real.pi * R) * (C : ℝ) ^ 2)
    have hρae : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Icc r R :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hρae] with p hp
    have hρ0 : 0 ≤ p.1 := hr.le.trans hp.1
    have hnorm := norm_fderiv_le_of_lipschitz ℝ (x₀ := circleMap 0 p.1
      (2 * Real.pi * p.2 - Real.pi)) hu
    have hρR : 2 * Real.pi * p.1 ≤ 2 * Real.pi * R := by nlinarith [Real.pi_pos, hp.2]
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul hρR (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _) (by positivity)
  have hleAA : ∀ᵐ ρ ∂μ, ∀ᵐ t ∂ν, q (ρ, t) ≤ (2 * Real.pi * R) * b (ρ, t) := by
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Icc] with ρ hρ hρmem
    filter_upwards [hρ] with t ht
    have hρ0 : 0 ≤ ρ := hr.le.trans hρmem.1
    have hd := norm_deriv_comp_circleMap_le hρ0 t ht
    have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hrad : ρ ^ 2 ≤ R * ρ := by nlinarith [hρmem.2]
    have hcoef : (2 * Real.pi * ρ) ^ 2 ≤ (2 * Real.pi * R) * (2 * Real.pi * ρ) := by
      nlinarith [mul_nonneg (sq_nonneg (2 * Real.pi)) (sub_nonneg.mpr hrad)]
    calc
      q (ρ, t) ≤ ‖fderiv ℝ u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))‖ ^ 2 *
          (2 * Real.pi * ρ) ^ 2 := by simpa only [q, mul_pow] using hs
      _ ≤ ‖fderiv ℝ u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))‖ ^ 2 *
          ((2 * Real.pi * R) * (2 * Real.pi * ρ)) :=
        mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
      _ = _ := by dsimp [b]; ring
  have hleE : ∀ᵐ ρ ∂μ, (∫ t, q (ρ, t) ∂ν) ≤ (2 * Real.pi * R) * ∫ t, b (ρ, t) ∂ν := by
    filter_upwards [hqi.prod_right_ae, hbi.prod_right_ae, hleAA] with ρ hqρ hbρ hle
    simpa only [integral_const_mul] using integral_mono_ae hqρ (hbρ.const_mul (2 * Real.pi * R)) hle
  have hiPolar : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖fderiv ℝ u (circleMap 0 p.1 p.2)‖ ^ 2)
      (Icc r R ×ˢ Icc (-Real.pi) Real.pi) (volume.prod volume) := by
    have hcir : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
      unfold circleMap
      fun_prop
    have hm : Measurable (fun p : ℝ × ℝ => p.1 * ‖fderiv ℝ u (circleMap 0 p.1 p.2)‖ ^ 2) :=
      measurable_fst.mul (((measurable_fderiv ℝ u).comp hcir.measurable).norm.pow_const 2)
    apply IntegrableOn.of_bound
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top) hm.aestronglyMeasurable
      (R * (C : ℝ) ^ 2)
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    have hρ0 : 0 ≤ p.1 := hr.le.trans hp.1.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul hp.1.2
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hu) 2)
      (sq_nonneg _) hR.le
  have heq := integral_annulus_eq_integral_circleMap_of_integrable
    (fun z => ‖fderiv ℝ u z‖ ^ 2) hr hiPolar
  have hbint : (∫ ρ, ∫ t, b (ρ, t) ∂ν ∂μ) =
      ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ u z‖ ^ 2 := by
    rw [heq]
    dsimp only [b, μ, ν]
    simp_rw [integral_const_mul]
    rw [← integral_const_mul]
    congr 1
    funext ρ
    ring
  refine ⟨hqi.integral_prod_left, ?_⟩
  have h := integral_mono_ae hqi.integral_prod_left
    (hbi.integral_prod_left.const_mul (2 * Real.pi * R)) hleE
  rw [integral_const_mul, hbint] at h
  exact h

theorem integrableOn_integral_norm_sq_deriv_circleMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : ℂ → F} {C : ℝ≥0} (hu : LipschitzWith C u) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    IntegrableOn (fun ρ => ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) t‖ ^ 2) (Icc r R) :=
  (integrableOn_and_integral_norm_sq_deriv_circleMap_radial_le hu hr hrR).1

theorem integral_norm_sq_deriv_circleMap_radial_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : ℂ → F} {C : ℝ≥0} (hu : LipschitzWith C u) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    (∫ ρ in Icc r R, ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => u (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) t‖ ^ 2) ≤
      (2 * Real.pi * R) * ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ u z‖ ^ 2 :=
  (integrableOn_and_integral_norm_sq_deriv_circleMap_radial_le hu hr hrR).2

end DifferentialGeometry.Analysis

end
