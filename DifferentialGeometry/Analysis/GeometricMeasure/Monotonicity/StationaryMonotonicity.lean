/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.StationaryCutoff

@[expose] public section

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Set Filter MeasureTheory Function Metric
open scoped Topology ENNReal

namespace Varifold

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ratio_nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    0 ≤ ‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2 :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem starProjection_sq_sub {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    ‖S.starProjection (y - ξ)‖ ^ 2 = ‖y - ξ‖ ^ 2 - ‖S.normalProjection (y - ξ)‖ ^ 2 := by
  have h := S.toSubmodule.norm_sq_eq_add_norm_sq_starProjection (y - ξ)
  change ‖y - ξ‖ ^ 2 = ‖S.starProjection (y - ξ)‖ ^ 2 +
    ‖S.normalProjection (y - ξ)‖ ^ 2 at h
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ratio_le_one {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    ‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2 ≤ 1 := by
  by_cases hy : y = ξ
  · simp [hy]
  have h : ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 - ‖S.normalProjection (y - ξ)‖ ^ 2 := starProjection_sq_sub S ξ y
  have hn : 0 < ‖y - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  rw [div_le_one hn]
  nlinarith [sq_nonneg ‖S.starProjection (y - ξ)‖]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_projection_eq_sq_mul_ratio {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    ‖S.normalProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 * (‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2) := by
  by_cases hy : y = ξ
  · simp [hy]
  · field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_project_eq_sq_mul_ratio {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 * (1 - ‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2) := by
  rw [starProjection_sq_sub S ξ y, norm_projection_eq_sq_mul_ratio S ξ y]
  by_cases hy : y = ξ
  · simp [hy]
  · have h : ‖y - ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    field_simp [h]

private theorem measurable_ratio {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ξ : E) : Measurable (fun z : E × Grassmannian n E ↦
      ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) := by
  have hnp : Measurable (fun z : E × Grassmannian n E ↦ z.2.normalProjection) := by
    have heq : (fun z : E × Grassmannian n E ↦ z.2.normalProjection) =
        fun z ↦ ContinuousLinearMap.id ℝ E - z.2.starProjection := by
      funext z
      simp [Grassmannian.normalProjection, Grassmannian.starProjection,
        Submodule.starProjection_orthogonal]
    rw [heq]
    exact measurable_const.sub (Grassmannian.measurable_starProjection.comp measurable_snd)
  have happ : Measurable (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
    ContinuousLinearMap.measurable_apply₂
  have hsub : Measurable (fun z : E × Grassmannian n E ↦ z.1 - ξ) :=
    measurable_fst.sub_const ξ
  have hnum : Measurable (fun z : E × Grassmannian n E ↦
      ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2) :=
    ((happ.comp (hnp.prodMk hsub)).norm).pow_const 2
  have hden : Measurable (fun z : E × Grassmannian n E ↦ ‖z.1 - ξ‖ ^ 2) :=
    (hsub.norm).pow_const 2
  exact hnum.div hden

variable {n : ℕ} {U : Set E}

theorem integrableOn_truncatedRadialDefect (V : Varifold n U) (ξ : E)
    {c : ℝ} (hc : 0 < c) {ρ : ℝ} (hball : closedBall ξ ρ ⊆ U) :
    IntegrableOn (truncatedRadialDefect ξ c hc)
      (closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E))) V.toMeasure := by
  apply (integrableOn_const (C := (c ^ n)⁻¹)
    (V.finite_on_compact _ (isCompact_closedBall ξ ρ) hball)).mono'
  · exact (measurable_truncatedRadialDefect ξ c hc).aestronglyMeasurable
  · exact Eventually.of_forall (norm_truncatedRadialDefect_le ξ hc)

theorem integrableOn_radialDefect_annulus (V : Varifold n U) (ξ : E)
    {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hball : closedBall ξ ρ ⊆ U) :
    IntegrableOn (fun z : E × Grassmannian n E ↦
      (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) / ‖z.1 - ξ‖ ^ n)
      ((closedBall ξ ρ \ closedBall ξ σ) ×ˢ univ) V.toMeasure := by
  apply ((V.integrableOn_truncatedRadialDefect ξ hσ hball).mono_set
    (prod_mono_left sdiff_subset)).congr_fun _
      ((measurableSet_closedBall.diff measurableSet_closedBall).prod MeasurableSet.univ)
  intro z hz
  have hr : σ < ‖z.1 - ξ‖ := by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hz.1.2
  simp only [truncatedRadialDefect, max_eq_right hr.le]

theorem stationaryOn.stationaryMonotonicity_real {V : Varifold n U}
    {ξ : E} {R : ℝ} (hV : V.stationaryOn (ball ξ R))
    (hball : closedBall ξ R ⊆ U) {σ ρ : ℝ}
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρR : ρ < R) :
    V.weight.real (closedBall ξ ρ) / ρ ^ n - V.weight.real (closedBall ξ σ) / σ ^ n =
      ∫ z in (closedBall ξ ρ \ closedBall ξ σ) ×ˢ (univ : Set (Grassmannian n E)),
        (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) / ‖z.1 - ξ‖ ^ n ∂V.toMeasure := by
  have hρ : 0 < ρ := hσ.trans_le hσρ
  let q := truncatedRadialDefect (n := n) ξ σ hσ
  let G := fun ε t ↦ ∫ z, scaledRadialCutoff ξ (monotonicityCutoff ε) t z.1 * q z ∂V.toMeasure
  have hGρ := V.tendsto_integral_radialCutoff ξ hρ hρR hball
    (measurable_truncatedRadialDefect ξ σ hσ).aestronglyMeasurable
    (fun z _ ↦ norm_truncatedRadialDefect_le ξ hσ z)
  have hGσ := V.tendsto_integral_radialCutoff ξ hσ (hσρ.trans_lt hρR) hball
    (measurable_truncatedRadialDefect ξ σ hσ).aestronglyMeasurable
    (fun z _ ↦ norm_truncatedRadialDefect_le ξ hσ z)
  have hGlim : Tendsto (fun ε ↦ G ε ρ - G ε σ) (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ z in closedBall ξ ρ ×ˢ univ, q z ∂V.toMeasure) -
        ∫ z in closedBall ξ σ ×ˢ univ, q z ∂V.toMeasure)) := hGρ.sub hGσ
  have hFlim := ((V.tendsto_cutoffMass ξ hρ hρR hball).div_const (ρ ^ n)).sub
    ((V.tendsto_cutoffMass ξ hσ (hσρ.trans_lt hρR) hball).div_const (σ ^ n))
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have hsum : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hid
  have hAlim : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ n) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [add_zero, one_pow] using hsum.pow n
  have hscale : Tendsto (fun ε : ℝ ↦ ρ * (1 + ε)) (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
    simpa only [add_zero, mul_one] using hsum.const_mul ρ
  have hsqueeze : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      G ε ρ - G ε σ ≤ V.cutoffMass ξ (monotonicityCutoff ε) ρ / ρ ^ n -
        V.cutoffMass ξ (monotonicityCutoff ε) σ / σ ^ n ∧
      V.cutoffMass ξ (monotonicityCutoff ε) ρ / ρ ^ n -
        V.cutoffMass ξ (monotonicityCutoff ε) σ / σ ^ n ≤
          (1 + ε) ^ n * (G ε ρ - G ε σ) := by
    filter_upwards [self_mem_nhdsWithin, hscale.eventually (gt_mem_nhds hρR)] with ε hε hεR
    exact stationaryOn.cutoff_squeeze (V := V) hV hε hσ hσρ hεR hball
  have heq : V.weight.real (closedBall ξ ρ) / ρ ^ n -
        V.weight.real (closedBall ξ σ) / σ ^ n =
      (∫ z in closedBall ξ ρ ×ˢ univ, q z ∂V.toMeasure) -
        ∫ z in closedBall ξ σ ×ˢ univ, q z ∂V.toMeasure := by
    apply le_antisymm
    · simpa only [one_mul] using
        le_of_tendsto_of_tendsto hFlim (hAlim.mul hGlim) (hsqueeze.mono fun _ h ↦ h.2)
    · exact le_of_tendsto_of_tendsto hGlim hFlim (hsqueeze.mono fun _ h ↦ h.1)
  rw [← setIntegral_sdiff (measurableSet_closedBall.prod MeasurableSet.univ)
    (V.integrableOn_truncatedRadialDefect ξ hσ
      ((closedBall_subset_closedBall hρR.le).trans hball))
    (prod_mono_left (closedBall_subset_closedBall hσρ))] at heq
  simp only [prod_sdiff_prod, sdiff_self, prod_empty, empty_union] at heq
  rw [heq]
  apply setIntegral_congr_fun
    ((measurableSet_closedBall.diff measurableSet_closedBall).prod MeasurableSet.univ)
  intro z hz
  have hr : σ < ‖z.1 - ξ‖ := by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hz.1.2
  simp only [truncatedRadialDefect, max_eq_right hr.le]

def normalizedBallMass (V : Varifold n U) (ξ : E) (ρ : ℝ) (_hρ : 0 < ρ) : ℝ≥0∞ :=
  V.weight (closedBall ξ ρ) / ENNReal.ofReal (ρ ^ n)

def normalizedBallMassFun (V : Varifold n U) (ξ : E) (ρ : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  V.normalizedBallMass ξ ρ.1 ρ.2

theorem normalizedBallMass_ne_top (V : Varifold n U) (ξ : E)
    {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall ξ ρ ⊆ U) :
    V.normalizedBallMass ξ ρ hρ ≠ ∞ := by
  apply ENNReal.div_ne_top (V.weight_finite_on_compact _ (isCompact_closedBall ξ ρ) hball)
  exact (ENNReal.ofReal_pos.mpr (pow_pos hρ n)).ne'

def annularMonotonicityDefect (V : Varifold n U) (ξ : E) (σ : ℝ) (_hσ : 0 < σ)
    (ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in (closedBall ξ ρ \ closedBall ξ σ) ×ˢ (univ : Set (Grassmannian n E)),
    ENNReal.ofReal ((‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) / ‖z.1 - ξ‖ ^ n) ∂V.toMeasure

theorem normalizedBallMass_eq_ofReal (V : Varifold n U) (ξ : E)
    {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall ξ ρ ⊆ U) :
    ENNReal.ofReal (V.weight.real (closedBall ξ ρ) / ρ ^ n) =
      V.normalizedBallMass ξ ρ hρ := by
  rw [normalizedBallMass, ENNReal.ofReal_div_of_pos (pow_pos hρ n), measureReal_def,
    ENNReal.ofReal_toReal (V.weight_finite_on_compact _ (isCompact_closedBall ξ ρ) hball)]

theorem stationaryOn.stationaryMonotonicity {V : Varifold n U}
    {ξ : E} {R : ℝ} (hV : V.stationaryOn (ball ξ R))
    (hball : closedBall ξ R ⊆ U) {σ ρ : ℝ}
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρR : ρ < R) :
    V.normalizedBallMass ξ σ hσ + V.annularMonotonicityDefect ξ σ hσ ρ =
      V.normalizedBallMass ξ ρ (hσ.trans_le hσρ) := by
  have hρ := hσ.trans_le hσρ
  have heq := stationaryOn.stationaryMonotonicity_real (V := V) hV hball hσ hσρ hρR
  have hnonneg : ∀ z : E × Grassmannian n E,
      0 ≤ (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) / ‖z.1 - ξ‖ ^ n :=
    fun z ↦ div_nonneg (ratio_nonneg z.2 ξ z.1) (pow_nonneg (norm_nonneg _) n)
  have hintnonneg : 0 ≤ ∫ z in (closedBall ξ ρ \ closedBall ξ σ) ×ˢ univ,
      (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) / ‖z.1 - ξ‖ ^ n ∂V.toMeasure := integral_nonneg hnonneg
  have hsum : V.weight.real (closedBall ξ σ) / σ ^ n +
      (∫ z in (closedBall ξ ρ \ closedBall ξ σ) ×ˢ univ,
        (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) / ‖z.1 - ξ‖ ^ n ∂V.toMeasure) =
      V.weight.real (closedBall ξ ρ) / ρ ^ n := by linarith
  have hρU := (closedBall_subset_closedBall hρR.le).trans hball
  have hσU := (closedBall_subset_closedBall hσρ).trans hρU
  have h := congrArg ENNReal.ofReal hsum
  have hmass : 0 ≤ V.weight.real (closedBall ξ σ) / σ ^ n :=
    div_nonneg ENNReal.toReal_nonneg (pow_pos hσ n).le
  rw [ENNReal.ofReal_add hmass hintnonneg,
    V.normalizedBallMass_eq_ofReal ξ hσ hσU, V.normalizedBallMass_eq_ofReal ξ hρ hρU,
    ofReal_integral_eq_lintegral_ofReal (V.integrableOn_radialDefect_annulus ξ hσ hρU)
      (Eventually.of_forall hnonneg)] at h
  exact h

theorem stationaryOn.normalizedBallMass_monotoneOn {V : Varifold n U}
    {ξ : E} {R : ℝ} (hV : V.stationaryOn (ball ξ R))
    (hball : closedBall ξ R ⊆ U) :
    MonotoneOn (V.normalizedBallMassFun ξ)
      {ρ : Set.Ioi (0 : ℝ) | (ρ : ℝ) < R} := by
  intro σ _ ρ hρ hσρ
  have h := stationaryOn.stationaryMonotonicity (V := V) hV hball
    (σ := (σ : ℝ)) (ρ := (ρ : ℝ)) σ.2 hσρ hρ
  rw [normalizedBallMassFun, normalizedBallMassFun, ← h]
  exact le_add_right le_rfl

def stationaryDensityRatio (V : Varifold n U) (ξ : E) (R : ℝ) (_hR : 0 < R) : ℝ≥0∞ :=
  sInf (V.normalizedBallMassFun ξ ''
    {ρ : Set.Ioi (0 : ℝ) | (ρ : ℝ) < R})

theorem stationaryDensityRatio_le (V : Varifold n U) {ξ : E} {R ρ : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ Ioo 0 R) :
    V.stationaryDensityRatio ξ R hR ≤ V.normalizedBallMass ξ ρ hρ.1 := by
  apply sInf_le
  exact mem_image_of_mem _ (show (⟨ρ, hρ.1⟩ : Set.Ioi (0 : ℝ)) ∈
    {ρ : Set.Ioi (0 : ℝ) | (ρ : ℝ) < R} from hρ.2)

theorem stationaryDensityRatio_ne_top (V : Varifold n U) {ξ : E} {R : ℝ}
    (hR : 0 < R) (hball : closedBall ξ R ⊆ U) :
    V.stationaryDensityRatio ξ R hR ≠ ∞ := by
  apply ne_top_of_le_ne_top (V.normalizedBallMass_ne_top ξ (half_pos hR)
    ((closedBall_subset_closedBall (half_le_self hR.le)).trans hball))
  exact V.stationaryDensityRatio_le hR ⟨half_pos hR, half_lt_self hR⟩

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
