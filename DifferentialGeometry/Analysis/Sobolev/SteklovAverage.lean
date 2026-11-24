module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Analysis.Integration.Convolution.Estimates
public import DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma abs_le_abs_of_mem_uIoc {r h : ℝ} (hr : r ∈ uIoc (0 : ℝ) h) :
    |r| ≤ |h| := by
  rcases (Set.mem_uIoc.mp hr) with ⟨hr0, hrh⟩ | ⟨hhr, hr0⟩
  · rw [abs_of_pos hr0, abs_of_pos (hr0.trans_le hrh)]
    exact hrh
  · rw [abs_of_nonpos hr0, abs_of_neg (hhr.trans_le hr0)]
    linarith

private lemma integrable_translate_mul_of_locallyIntegrable
    {u ψ : E → ℝ} (hu : LocallyIntegrable u volume)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (v : E) (r : ℝ) :
    Integrable (fun x => u (x + r • v) * ψ x) volume := by
  classical
  let T : E ≃ᵐ E := MeasurableEquiv.addRight (r • v)
  have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume _
  have hbase : Integrable (fun y => u y * ψ (y - r • v)) volume := by
    have hcont : Continuous (fun y : E => ψ (y - r • v)) :=
      hψ.comp (continuous_id.sub continuous_const)
    have hc : HasCompactSupport (fun y : E => ψ (y - r • v)) :=
      hψc.comp_homeomorph (Homeomorph.subRight (r • v))
    simpa only [smul_eq_mul, mul_comm] using
      hu.integrable_smul_left_of_hasCompactSupport hcont hc
  have hcomp := hT.integrable_comp_of_integrable hbase
  convert hcomp using 1
  ext x
  simp only [T, MeasurableEquiv.coe_addRight, Function.comp_apply, add_sub_cancel_right]

private lemma integrable_translate_mul_prod_of_locallyIntegrable
    {u ψ : E → ℝ} (hu : LocallyIntegrable u volume)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {v : E} (hv : ‖v‖ ≤ 1) (h : ℝ) :
    Integrable (fun p : ℝ × E => u (p.2 + p.1 • v) * ψ p.2)
      ((volume.restrict (uIoc 0 h)).prod volume) := by
  classical
  let μ : Measure ℝ := volume.restrict (uIoc 0 h)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_uIoc]⟩
  have hmp : MeasurePreserving (fun p : ℝ × E => (p.1, p.2 + p.1 • v))
      (μ.prod volume) (μ.prod volume) := by
    have h' := (MeasurePreserving.id (volume.restrict (uIoc 0 h))).skew_product
      (g := fun r (x : E) => x + r • v)
      (μc := (volume : Measure E)) (μd := (volume : Measure E))
      (measurable_snd.add (measurable_fst.smul_const v))
      (Eventually.of_forall fun r => (measurePreserving_add_right volume (r • v)).map_eq)
    simpa only [id_eq] using h'
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × E => u (p.2 + p.1 • v) * ψ p.2) (μ.prod volume) := by
    have hu2 : AEStronglyMeasurable (fun p : ℝ × E => u p.2) (μ.prod volume) :=
      hu.aestronglyMeasurable.comp_snd
    have hcomp : AEStronglyMeasurable
        ((fun p : ℝ × E => u p.2) ∘ fun p : ℝ × E => (p.1, p.2 + p.1 • v))
        (μ.prod volume) :=
      hu2.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have hψ2 : AEStronglyMeasurable (fun p : ℝ × E => ψ p.2) (μ.prod volume) :=
      (hψ.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
    convert hcomp.mul hψ2 using 1
    ext p
    rfl
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards with r
    exact integrable_translate_mul_of_locallyIntegrable hu hψ hψc v r
  · obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    let K : Set E := Metric.cthickening |h| (tsupport ψ)
    have hK : IsCompact K := hψc.cthickening
    let B : ℝ := ∫ x in K, ‖u x‖ * M
    have hKint : IntegrableOn (fun x => ‖u x‖ * M) K volume :=
      (hu.integrableOn_isCompact hK).norm.mul_const M
    have hbound (r : ℝ) (hr : r ∈ uIoc (0 : ℝ) h) :
        ∫ x, ‖u (x + r • v) * ψ x‖ ≤ B := by
      have hleft_int : Integrable (fun x => ‖u x‖ * ‖ψ (x - r • v)‖) volume := by
        have hcont : Continuous (fun y : E => ψ (y - r • v)) :=
          hψ.comp (continuous_id.sub continuous_const)
        have hc : HasCompactSupport (fun y : E => ψ (y - r • v)) :=
          hψc.comp_homeomorph (Homeomorph.subRight (r • v))
        have hbase : Integrable (fun x => u x * ψ (x - r • v)) volume := by
          simpa only [smul_eq_mul, mul_comm] using
            hu.integrable_smul_left_of_hasCompactSupport hcont hc
        simpa only [norm_mul] using hbase.norm
      have hright_int : Integrable
          (fun x => ‖u x‖ * (M * K.indicator (fun _ => 1) x)) volume := by
        have hKi : Integrable (K.indicator (fun x => ‖u x‖ * M)) volume := by
          rw [integrable_indicator_iff hK.measurableSet]
          exact hKint
        convert hKi using 1
        funext x
        by_cases hx : x ∈ K <;> simp [hx, mul_comm]
      calc
        ∫ x, ‖u (x + r • v) * ψ x‖
            = ∫ x, ‖u (x + r • v)‖ * ‖ψ x‖ := by simp only [norm_mul]
        _ = ∫ x, ‖u x‖ * ‖ψ (x - r • v)‖ := by
          rw [show (fun x : E => ‖u (x + r • v)‖ * ‖ψ x‖) =
              fun x => (fun y : E => ‖u y‖ * ‖ψ (y - r • v)‖) (x + r • v) by
            funext x
            simp only [add_sub_cancel_right]]
          exact integral_add_right_eq_self
            (fun y : E => ‖u y‖ * ‖ψ (y - r • v)‖) (r • v)
        _ ≤ ∫ x, ‖u x‖ * (M * K.indicator (fun _ => 1) x) := by
          apply integral_mono hleft_int hright_int
          intro x
          dsimp only
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx]
            have hxle : ‖ψ (x - r • v)‖ ≤ M := hM _
            nlinarith [norm_nonneg (u x), norm_nonneg (ψ (x - r • v))]
          · rw [Set.indicator_of_notMem hx]
            have hzero : ψ (x - r • v) = 0 := by
              by_contra hne
              have hy : x - r • v ∈ tsupport ψ :=
                subset_tsupport _ (Function.mem_support.mpr hne)
              apply hx
              apply Metric.mem_cthickening_of_dist_le x (x - r • v) |h| (tsupport ψ) hy
              rw [dist_eq_norm]
              have hle : |r| * ‖v‖ ≤ |h| := by
                calc
                  |r| * ‖v‖ ≤ |h| * 1 :=
                    mul_le_mul (abs_le_abs_of_mem_uIoc hr) hv (norm_nonneg _) (abs_nonneg _)
                  _ = |h| := mul_one _
              simpa only [sub_sub_cancel, norm_smul, Real.norm_eq_abs] using hle
            rw [hzero, norm_zero]
            simp
        _ = B := by
          rw [show (fun x : E => ‖u x‖ * (M * K.indicator (fun _ => 1) x)) =
              K.indicator (fun x => ‖u x‖ * M) by
            funext x
            by_cases hx : x ∈ K <;> simp [hx, mul_comm]]
          rw [integral_indicator hK.measurableSet]
    have hInt_meas : AEStronglyMeasurable
        (fun r : ℝ => ∫ x, ‖u (x + r • v) * ψ x‖) μ :=
      hmeas.norm.integral_prod_right'
    refine Integrable.of_bound hInt_meas B ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact hbound r hr


private lemma integral_fderiv_shift_eq_sub
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) (h : ℝ) (x : E) :
    (∫ r in (0 : ℝ)..h, fderiv ℝ φ (x - r • v) v) = φ x - φ (x - h • v) := by
  have hd (r : ℝ) : HasDerivAt (fun r => φ (x - r • v))
      (-fderiv ℝ φ (x - r • v) v) r := by
    have hline : HasDerivAt (fun r : ℝ => x - r • v) (-v) r := by
      have hsmul : HasDerivAt (fun r : ℝ => r • v) v r := by
        simpa using (hasDerivAt_id r).smul_const v
      exact hsmul.const_sub x
    have hdφ : HasFDerivAt φ (fderiv ℝ φ (x - r • v)) (x - r • v) :=
      (hφ.differentiable (by simp) _).hasFDerivAt
    rw [← map_neg]
    exact hdφ.comp_hasDerivAt r hline
  have hi : IntervalIntegrable (fun r : ℝ => fderiv ℝ φ (x - r • v) v) volume 0 h :=
    (((hφ.continuous_fderiv (by simp)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi.neg
  rw [intervalIntegral.integral_neg] at he
  simpa only [zero_smul, sub_zero] using (neg_eq_iff_eq_neg.mp he).trans (neg_sub _ _)

private lemma integral_slope_mul_eq_neg_integral_mul_slope_of_integrable
    {T : E ≃ᵐ E} (hT : MeasurePreserving T volume volume) {f g : E → ℝ}
    (hfTg : Integrable (fun x => f (T x) * g x) volume)
    (hfg : Integrable (fun x => f x * g x) volume)
    (hfgTs : Integrable (fun x => f x * g (T.symm x)) volume)
    {h : ℝ} (hh : h ≠ 0) :
    (∫ x, ((f (T x) - f x) / h) * g x) =
      -∫ x, f x * ((g x - g (T.symm x)) / h) := by
  have hLHS : (∫ x, ((f (T x) - f x) / h) * g x) =
      ((∫ x, f (T x) * g x) - ∫ x, f x * g x) / h := by
    rw [← integral_sub hfTg hfg, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    field_simp [hh]
  have hRHS : (∫ x, f x * ((g x - g (T.symm x)) / h)) =
      ((∫ x, f x * g x) - ∫ x, f x * g (T.symm x)) / h := by
    rw [← integral_sub hfg hfgTs, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  have hsubst : (∫ x, f (T x) * g x) = ∫ x, f x * g (T.symm x) := by
    have hcv := hT.integral_comp' (fun y => f y * g (T.symm y))
    simpa only [MeasurableEquiv.symm_apply_apply] using hcv
  rw [hLHS, hRHS, hsubst]
  ring

theorem hasWeakPartialDeriv_steklovAverage
    {u : E → ℝ} (hu : LocallyIntegrable u volume) (k : Fin d) (h : ℝ) :
    DeGiorgi.HasWeakPartialDeriv k
      (fun x => (u (x + h • EuclideanSpace.single k 1) - u x) / h)
      (fun x => h⁻¹ • ∫ r in (0 : ℝ)..h, u (x + r • EuclideanSpace.single k 1)) univ := by
  by_cases hh : h = 0
  · subst h
    intro φ _ _ _
    simp only [zero_smul, add_zero, sub_self, zero_div, inv_zero, intervalIntegral.integral_same,
      zero_mul, integral_zero, neg_zero]
  · intro φ hφ hφc _
    let v : E := EuclideanSpace.single k 1
    have hv : ‖v‖ ≤ 1 := by
      rw [show ‖v‖ = 1 by simp [v]]
    let Dφ : E → ℝ := fun x => fderiv ℝ φ x v
    have hDφ : Continuous Dφ :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDφc : HasCompactSupport Dφ := hφc.fderiv_apply (𝕜 := ℝ) v
    have hjoint := integrable_translate_mul_prod_of_locallyIntegrable hu hDφ hDφc hv h
    have hjoint' : Integrable (fun p : ℝ × E => u p.2 * Dφ (p.2 - p.1 • v))
        ((volume.restrict (uIoc 0 h)).prod volume) := by
      let μ : Measure ℝ := volume.restrict (uIoc 0 h)
      have hmp : MeasurePreserving (fun p : ℝ × E => (p.1, p.2 + p.1 • v))
          (μ.prod volume) (μ.prod volume) := by
        have h' := (MeasurePreserving.id (volume.restrict (uIoc 0 h))).skew_product
          (g := fun r (x : E) => x + r • v)
          (μc := (volume : Measure E)) (μd := (volume : Measure E))
          (measurable_snd.add (measurable_fst.smul_const v))
          (Eventually.of_forall fun r => (measurePreserving_add_right volume (r • v)).map_eq)
        simpa only [id_eq] using h'
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × E => u p.2 * Dφ (p.2 - p.1 • v)) (μ.prod volume) := by
        have hu2 : AEStronglyMeasurable (fun p : ℝ × E => u p.2) (μ.prod volume) :=
          hu.aestronglyMeasurable.comp_snd
        have hDφ2 : AEStronglyMeasurable
            (fun p : ℝ × E => Dφ (p.2 - p.1 • v)) (μ.prod volume) :=
          (hDφ.comp (continuous_snd.sub (continuous_fst.smul continuous_const))).stronglyMeasurable
            |>.aestronglyMeasurable
        exact hu2.mul hDφ2
      have hcomp := hmp.integrable_comp hmeas
      refine hcomp.mp ?_
      convert hjoint using 1
      ext p
      simp only [Function.comp_apply, add_sub_cancel_right]
    have hpair : (∫ x, (h⁻¹ * ∫ r in (0 : ℝ)..h, u (x + r • v)) * Dφ x) =
        ∫ x, u x * ((φ x - φ (x - h • v)) / h) := by
      calc
        (∫ x, (h⁻¹ * ∫ r in (0 : ℝ)..h, u (x + r • v)) * Dφ x)
            = h⁻¹ * ∫ x, ∫ r in (0 : ℝ)..h, u (x + r • v) * Dφ x := by
          simp_rw [intervalIntegral.integral_mul_const]
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by ring
        _ = h⁻¹ * ∫ r in (0 : ℝ)..h, ∫ x, u (x + r • v) * Dφ x := by
          congr 1
          exact (intervalIntegral_integral_swap hjoint).symm
        _ = h⁻¹ * ∫ r in (0 : ℝ)..h, ∫ x, u x * Dφ (x - r • v) := by
          congr 1
          apply intervalIntegral.integral_congr
          intro r _
          dsimp only
          rw [show (fun x : E => u (x + r • v) * Dφ x) =
              fun x => (fun y : E => u y * Dφ (y - r • v)) (x + r • v) by
            funext x
            simp only [add_sub_cancel_right]]
          exact integral_add_right_eq_self (fun y : E => u y * Dφ (y - r • v)) (r • v)
        _ = h⁻¹ * ∫ x, ∫ r in (0 : ℝ)..h, u x * Dφ (x - r • v) := by
          congr 1
          exact intervalIntegral_integral_swap hjoint'
        _ = h⁻¹ * ∫ x, u x * (φ x - φ (x - h • v)) := by
          congr 1
          apply integral_congr_ae
          refine Eventually.of_forall fun x => ?_
          dsimp only
          rw [intervalIntegral.integral_const_mul]
          exact congrArg (fun y => u x * y) (integral_fderiv_shift_eq_sub hφ v h x)
        _ = _ := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          refine Eventually.of_forall fun x => ?_
          field_simp [hh]
    let T : E ≃ᵐ E := MeasurableEquiv.addRight (h • v)
    have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume _
    have hfTg : Integrable (fun x => u (T x) * φ x) volume := by
      have h := integrable_translate_mul_of_locallyIntegrable hu hφ.continuous hφc v h
      convert h using 1
      ext x
      simp only [T, MeasurableEquiv.coe_addRight]
    have hfg : Integrable (fun x => u x * φ x) volume := by
      simpa only [smul_eq_mul, mul_comm] using
        hu.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hfgTs : Integrable (fun x => u x * φ (T.symm x)) volume := by
      have hcont : Continuous (fun y : E => φ (y - h • v)) :=
        hφ.continuous.comp (continuous_id.sub continuous_const)
      have hcs : HasCompactSupport (fun y : E => φ (y - h • v)) :=
        hφc.comp_homeomorph (Homeomorph.subRight (h • v))
      have hbase : Integrable (fun x => u x * φ (x - h • v)) volume := by
        simpa only [smul_eq_mul, mul_comm] using
          hu.integrable_smul_left_of_hasCompactSupport hcont hcs
      convert hbase using 1
      ext x
      simp only [T, MeasurableEquiv.symm_addRight, MeasurableEquiv.coe_addRight,
        sub_eq_add_neg]
    have hslope := integral_slope_mul_eq_neg_integral_mul_slope_of_integrable
      hT hfTg hfg hfgTs hh
    have hslope' : (∫ x, ((u (x + h • v) - u x) / h) * φ x) =
        -∫ x, u x * ((φ x - φ (x - h • v)) / h) := by
      simpa only [T, MeasurableEquiv.coe_addRight, MeasurableEquiv.symm_addRight,
        sub_eq_add_neg] using hslope
    simp only [Measure.restrict_univ]
    change (∫ x, (h⁻¹ * ∫ r in (0 : ℝ)..h, u (x + r • v)) * Dφ x) =
      -∫ x, ((u (x + h • v) - u x) / h) * φ x
    rw [hpair, hslope']
    ring

end DifferentialGeometry.Analysis.Sobolev
