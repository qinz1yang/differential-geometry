module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Integral
namespace Measure

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem eLpNorm_comp_le_of_jacobian_lower_bound {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {Ω Ω' : Set (E)}
    (hΩ : IsOpen Ω)
    {Phi : E → E}
    (hPhi : ContDiffOn ℝ 1 Phi Ω) (hmaps : Set.MapsTo Phi Ω Ω')
    (hinj : Set.InjOn Phi Ω) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ Ω, c ≤ |(fderiv ℝ Phi x).det|)
    (f : E → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict Ω')) :
    eLpNorm (fun x => f (Phi x)) p (volume.restrict Ω) ≤
      ENNReal.ofReal ((1 / c) ^ (1 / p.toReal)) *
        eLpNorm f p (volume.restrict Ω') := by
  classical
  have hp_zero : p ≠ 0 := by
    intro hpz
    rw [hpz] at hp1
    exact absurd hp1 (by norm_num)
  set q := p.toReal with hq_def
  have hq_pos : 0 < q := ENNReal.toReal_pos hp_zero hptop
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  have himage_subset : Phi '' Ω ⊆ Ω' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmaps hx
  have hPhi_deriv : ∀ x ∈ Ω, HasFDerivWithinAt Phi (fderiv ℝ Phi x) Ω x := by
    intro x hx
    simpa [fderivWithin_of_isOpen hΩ hx] using
      (hPhi.differentiableOn_one x hx).hasFDerivWithinAt
  have hchange (g : E → ℝ≥0∞) :
      ∫⁻ y in Phi '' Ω, g y ∂volume =
        ∫⁻ x in Ω, ENNReal.ofReal |(fderiv ℝ Phi x).det| * g (Phi x) ∂volume :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hΩ_meas hPhi_deriv hinj g
  have hphi_aemeas : AEMeasurable Phi (volume.restrict Ω) :=
    hPhi.continuousOn.aemeasurable hΩ_meas
  have hpre_null {s : Set (E)} (hs : MeasurableSet s)
      (hzero : volume (s ∩ Ω') = 0) :
      volume (Phi ⁻¹' s ∩ Ω) = 0 := by
    have hchange_s := hchange (s.indicator fun _ => (1 : ℝ≥0∞))
    have hleft : ∫⁻ y in Phi '' Ω, s.indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume =
        volume (s ∩ Phi '' Ω) := by
      rw [← Measure.restrict_apply hs]
      exact lintegral_indicator_one (μ := volume.restrict (Phi '' Ω)) hs
    have hzero_image : volume (s ∩ Phi '' Ω) = 0 :=
      measure_mono_null (fun x hx => show x ∈ s ∩ Ω' from ⟨hx.1, himage_subset hx.2⟩) hzero
    have hright_zero : ∫⁻ x in Ω,
        ENNReal.ofReal |(fderiv ℝ Phi x).det| *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x) ∂volume = 0 := by
      rw [← hchange_s, hleft, hzero_image]
    have hconst : ENNReal.ofReal c *
        (∫⁻ x in Ω, s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x) ∂volume) ≤
        ∫⁻ x in Ω,
          ENNReal.ofReal |(fderiv ℝ Phi x).det| *
            s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' hΩ_meas]
      refine Eventually.of_forall ?_
      intro x hx
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hdet x hx)) (zero_le)
    have hpre_meas : NullMeasurableSet (Phi ⁻¹' s) (volume.restrict Ω) :=
      hphi_aemeas.nullMeasurableSet_preimage hs
    have hpre_int :
        ∫⁻ x in Ω, s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x) ∂volume =
          volume (Phi ⁻¹' s ∩ Ω) := by
      rw [show (fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x)) =
          (Phi ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) by
        funext x
        simp only [Set.indicator, Set.mem_preimage]]
      rw [setLIntegral_indicator₀ (μ := volume) (f := fun _ => (1 : ℝ≥0∞))
        (s := Phi ⁻¹' s) (t := Ω) hpre_meas]
      simp
    have hzero' : ENNReal.ofReal c * volume (Phi ⁻¹' s ∩ Ω) = 0 := by
      rw [hright_zero] at hconst
      rw [hpre_int] at hconst
      exact le_antisymm hconst (zero_le)
    have hcpos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    exact (mul_eq_zero.mp hzero').resolve_left hcpos.ne'
  have hmap_ac : (volume.restrict Ω).map Phi ≪ volume.restrict Ω' := by
    refine Measure.AbsolutelyContinuous.mk ?_
    intro s hs hs_zero
    rw [Measure.restrict_apply hs] at hs_zero
    rw [Measure.map_apply_of_aemeasurable hphi_aemeas hs,
      Measure.restrict_apply₀' hΩ.nullMeasurableSet]
    exact hpre_null hs hs_zero
  have hcomp : AEStronglyMeasurable (fun x => f (Phi x)) (volume.restrict Ω) :=
    (hf.mono_ac hmap_ac).comp_aemeasurable hphi_aemeas
  have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint_le :
      ENNReal.ofReal c *
          ∫⁻ x, ‖f (Phi x)‖ₑ ^ q ∂(volume.restrict Ω) ≤
        ∫⁻ x,
          ENNReal.ofReal |(fderiv ℝ Phi x).det| * ‖f (Phi x)‖ₑ ^ q
            ∂(volume.restrict Ω) := by
    rw [← lintegral_const_mul' _ _ hc_ne_top]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' hΩ_meas]
    refine Eventually.of_forall ?_
    intro x hx
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (hdet x hx)) (zero_le)
  have hint_le' :
      ENNReal.ofReal c *
          ∫⁻ x, ‖f (Phi x)‖ₑ ^ q ∂(volume.restrict Ω) ≤
        ∫⁻ y, ‖f y‖ₑ ^ q ∂(volume.restrict Ω') := by
    have hchg := hchange (fun y => ‖f y‖ₑ ^ q)
    calc
      ENNReal.ofReal c *
          ∫⁻ x, ‖f (Phi x)‖ₑ ^ q ∂(volume.restrict Ω) ≤
        ∫⁻ y in Phi '' Ω, ‖f y‖ₑ ^ q ∂volume := by
          rw [hchg]
          exact hint_le
      _ ≤ ∫⁻ y in Ω', ‖f y‖ₑ ^ q ∂volume := lintegral_mono_set himage_subset
  have hLHS :
      ∫⁻ x, ‖f (Phi x)‖ₑ ^ q ∂(volume.restrict Ω) =
        eLpNorm (fun x => f (Phi x)) p (volume.restrict Ω) ^ q := by
    rw [eLpNorm_eq_eLpNorm' hp_zero hptop hcomp, hq_def]
    exact lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq_pos
  have hRHS :
      ∫⁻ y, ‖f y‖ₑ ^ q ∂(volume.restrict Ω') =
        eLpNorm f p (volume.restrict Ω') ^ q := by
    rw [eLpNorm_eq_eLpNorm' hp_zero hptop hf, hq_def]
    exact lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq_pos
  rw [hLHS, hRHS] at hint_le'
  set A : ℝ≥0∞ := eLpNorm (fun x => f (Phi x)) p (volume.restrict Ω) with hA_def
  set B : ℝ≥0∞ := eLpNorm f p (volume.restrict Ω') with hB_def
  set j : ℝ≥0∞ := ENNReal.ofReal c with hj_def
  have hj_pos : 0 < j := by rw [hj_def]; exact ENNReal.ofReal_pos.mpr hc
  have hj_ne_zero : j ≠ 0 := hj_pos.ne'
  have hj_ne_top : j ≠ ⊤ := by rw [hj_def]; exact ENNReal.ofReal_ne_top
  have hAq_le : A ^ q ≤ j⁻¹ * B ^ q := by
    have h1 : A ^ q = j⁻¹ * (j * A ^ q) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hj_ne_zero hj_ne_top, one_mul]
    rw [h1]
    gcongr
  have h1q_nonneg : (0 : ℝ) ≤ 1 / q := by positivity
  have hpow_le : (A ^ q) ^ (1 / q) ≤ (j⁻¹ * B ^ q) ^ (1 / q) :=
    ENNReal.rpow_le_rpow hAq_le h1q_nonneg
  have hLHS_simp : (A ^ q) ^ (1 / q) = A := by
    rw [← ENNReal.rpow_mul, mul_one_div, div_self hq_pos.ne', ENNReal.rpow_one]
  have hRHS_simp : (j⁻¹ * B ^ q) ^ (1 / q) = j⁻¹ ^ (1 / q) * B := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1q_nonneg]
    congr 1
    rw [← ENNReal.rpow_mul, mul_one_div, div_self hq_pos.ne', ENNReal.rpow_one]
  rw [hLHS_simp, hRHS_simp] at hpow_le
  have hinv_real : j⁻¹ = ENNReal.ofReal (1 / c) := by
    change (ENNReal.ofReal c)⁻¹ = ENNReal.ofReal (1 / c)
    rw [← ENNReal.ofReal_inv_of_pos hc, one_div]
  rw [hinv_real,
      ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < 1 / c)] at hpow_le
  exact hpow_le

theorem quasiMeasurePreserving_of_measurable_of_differentiable_leftInverse
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    {Phi Psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hPhi : Measurable Phi) (hPsi : Differentiable ℝ Psi)
    (hmaps : Set.MapsTo Phi Ω Ω') (hmapsInv : Set.MapsTo Psi Ω' Ω)
    (hleft : Set.LeftInvOn Psi Phi Ω) (hright : Set.RightInvOn Psi Phi Ω') :
    Measurable Phi ∧
      MeasureTheory.QuasiMeasurePreserving Phi (volume.restrict Ω) (volume.restrict Ω') := by
  classical
  refine ⟨hPhi, hPhi.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hs_zero
  rw [Measure.restrict_apply hs] at hs_zero
  have hpre_meas : MeasurableSet (Phi ⁻¹' s) := hPhi hs
  have hpre_eq : Phi ⁻¹' s ∩ Ω = Psi '' (s ∩ Ω') := by
    ext x
    constructor
    · rintro ⟨hxs, hxΩ⟩
      exact ⟨Phi x, ⟨hxs, hmaps hxΩ⟩, hleft hxΩ⟩
    · rintro ⟨y, ⟨hys, hyΩ'⟩, hxy⟩
      refine ⟨?_, ?_⟩
      · have hPhiPsi : Phi (Psi y) = y := hright hyΩ'
        rw [← hxy]
        change Phi (Psi y) ∈ s
        rw [hPhiPsi]
        exact hys
      · rw [← hxy]
        exact hmapsInv hyΩ'
  rw [Measure.map_apply hPhi hs, Measure.restrict_apply hpre_meas, hpre_eq]
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume) hPsi.differentiableOn hs_zero

theorem quasiMeasurePreserving_of_jacobian_lower_bound {d : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    {Phi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hPhi : ContDiffOn ℝ 1 Phi Ω) (hPhi_meas : Measurable Phi)
    (hmaps : Set.MapsTo Phi Ω Ω')
    (hinj : Set.InjOn Phi Ω) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ Ω, c ≤ |(fderiv ℝ Phi x).det|) :
    Measurable Phi ∧
      MeasureTheory.QuasiMeasurePreserving Phi (volume.restrict Ω) (volume.restrict Ω') := by
  classical
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  have himage_subset : Phi '' Ω ⊆ Ω' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmaps hx
  have hPhi_deriv : ∀ x ∈ Ω, HasFDerivWithinAt Phi (fderiv ℝ Phi x) Ω x := by
    intro x hx
    simpa [fderivWithin_of_isOpen hΩ hx] using
      (hPhi.differentiableOn_one x hx).hasFDerivWithinAt
  have hchange (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
      ∫⁻ y in Phi '' Ω, g y ∂volume =
        ∫⁻ x in Ω, ENNReal.ofReal |(fderiv ℝ Phi x).det| * g (Phi x) ∂volume :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hΩ_meas hPhi_deriv hinj g
  have hphi_aemeas : AEMeasurable Phi (volume.restrict Ω) :=
    hPhi.continuousOn.aemeasurable hΩ_meas
  have hpre_null {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
      (hzero : volume (s ∩ Ω') = 0) :
      volume (Phi ⁻¹' s ∩ Ω) = 0 := by
    have hchange_s := hchange (s.indicator fun _ => (1 : ℝ≥0∞))
    have hleft : ∫⁻ y in Phi '' Ω, s.indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume =
        volume (s ∩ Phi '' Ω) := by
      rw [← Measure.restrict_apply hs]
      exact lintegral_indicator_one (μ := volume.restrict (Phi '' Ω)) hs
    have hzero_image : volume (s ∩ Phi '' Ω) = 0 :=
      measure_mono_null (fun x hx => show x ∈ s ∩ Ω' from ⟨hx.1, himage_subset hx.2⟩) hzero
    have hright_zero : ∫⁻ x in Ω,
        ENNReal.ofReal |(fderiv ℝ Phi x).det| *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x) ∂volume = 0 := by
      rw [← hchange_s, hleft, hzero_image]
    have hconst : ENNReal.ofReal c *
        (∫⁻ x in Ω, s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x) ∂volume) ≤
        ∫⁻ x in Ω,
          ENNReal.ofReal |(fderiv ℝ Phi x).det| *
            s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' hΩ_meas]
      refine Eventually.of_forall ?_
      intro x hx
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hdet x hx)) (zero_le)
    have hpre_meas : NullMeasurableSet (Phi ⁻¹' s) (volume.restrict Ω) :=
      hphi_aemeas.nullMeasurableSet_preimage hs
    have hpre_int :
        ∫⁻ x in Ω, s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x) ∂volume =
          volume (Phi ⁻¹' s ∩ Ω) := by
      rw [show (fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (Phi x)) =
          (Phi ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) by
        funext x
        simp only [Set.indicator, Set.mem_preimage]]
      rw [setLIntegral_indicator₀ (μ := volume) (f := fun _ => (1 : ℝ≥0∞))
        (s := Phi ⁻¹' s) (t := Ω) hpre_meas]
      simp
    have hzero' : ENNReal.ofReal c * volume (Phi ⁻¹' s ∩ Ω) = 0 := by
      rw [hright_zero] at hconst
      rw [hpre_int] at hconst
      exact le_antisymm hconst (zero_le)
    have hcpos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    exact (mul_eq_zero.mp hzero').resolve_left hcpos.ne'
  refine ⟨hPhi_meas, hPhi_meas.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hs_zero
  rw [Measure.map_apply hPhi_meas hs,
    Measure.restrict_apply₀' hΩ.nullMeasurableSet]
  rw [Measure.restrict_apply hs] at hs_zero
  exact hpre_null hs hs_zero

end Measure
end Integral
end DifferentialGeometry
