/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.RadialCutoffDifferentiation

@[expose] public section

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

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


open Set Filter MeasureTheory Function Metric
open scoped Topology ENNReal

variable {n : ℕ} {U : Set E}

def weightedRadialVectorField (ξ : E) (h : E → ℝ)
    (φ : ℝ → ℝ) (ρ : ℝ) (y : E) : E :=
  h y • squaredRadialVectorField ξ (fun t ↦ φ (t / ρ ^ 2)) y

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem contDiff_weightedRadialVectorField (ξ : E)
    {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (ρ : ℝ) :
    ContDiff ℝ 1 (weightedRadialVectorField ξ h φ ρ) :=
  hh.smul (contDiff_squaredRadialVectorField ξ (hφ.comp (contDiff_id.div_const _)))

theorem tangentialDivergence_weightedRadialVectorField (ξ y : E)
    (S : Grassmannian n E) {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    tangentialDivergence (weightedRadialVectorField ξ h φ ρ) y S =
      n * (scaledRadialCutoff ξ φ ρ y * h y) -
        ρ * (scaledRadialCutoffDeriv ξ φ ρ y * h y) +
        ρ * (scaledRadialCutoffDeriv ξ φ ρ y * ((‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2) * h y)) +
        scaledRadialCutoff ξ φ ρ y * (fderiv ℝ h y) (S.starProjection (y - ξ)) := by
  let η : ℝ → ℝ := fun t ↦ φ (t / ρ ^ 2)
  have hη : ContDiff ℝ 1 η := hφ.comp (contDiff_id.div_const _)
  have hdη : HasDerivAt η (deriv φ (‖y - ξ‖ ^ 2 / ρ ^ 2) / ρ ^ 2) (‖y - ξ‖ ^ 2) := by
    convert ((hφ.differentiable_one _).hasDerivAt).comp (‖y - ξ‖ ^ 2)
      ((hasDerivAt_id _).div_const (ρ ^ 2)) using 1 <;> simp [η, div_eq_mul_inv, Function.comp_def]
  change tangentialDivergence (fun z ↦ h z • squaredRadialVectorField ξ η z) y S = _
  rw [tangentialDivergence_smul h _ y S hh.differentiable_one.differentiableAt
    (contDiff_squaredRadialVectorField ξ hη).differentiable_one.differentiableAt,
    tangentialDivergence_squaredRadialVectorField ξ y S hdη, norm_project_eq_sq_mul_ratio S ξ y]
  simp only [squaredRadialVectorField, Grassmannian.starProjection, map_smul, smul_eq_mul,
    η, scaledRadialCutoff, scaledRadialCutoffDeriv]
  by_cases hy : y = ξ
  · simp [hy]
    ring
  · have h : ‖y - ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    field_simp [h]
    ring

def weightedCutoffMass (V : Varifold n U) (ξ : E)
    (h : E → ℝ) (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ z, scaledRadialCutoff ξ φ ρ z.1 * h z.1 ∂V.toMeasure

def weightedCutoffNormalMass (V : Varifold n U) (ξ : E)
    (h : E → ℝ) (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ z, scaledRadialCutoff ξ φ ρ z.1 * ((‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) * h z.1) ∂V.toMeasure

theorem weightedCutoffMass_eq_weight_integral (V : Varifold n U) (ξ : E)
    {h : E → ℝ} (hh : Continuous h) {φ : ℝ → ℝ} (hφ : Continuous φ) (ρ : ℝ) :
    V.weightedCutoffMass ξ h φ ρ = ∫ y, scaledRadialCutoff ξ φ ρ y * h y ∂V.weight := by
  have hm : AEStronglyMeasurable (fun y ↦ scaledRadialCutoff ξ φ ρ y * h y)
      (V.toMeasure.map Prod.fst) :=
    (show Continuous (fun y ↦ scaledRadialCutoff ξ φ ρ y * h y) from
      (hφ.comp (by fun_prop)).mul hh).aestronglyMeasurable
  exact (integral_map measurable_fst.aemeasurable hm).symm

theorem hasDerivAt_weightedCutoffMass (V : Varifold n U) (ξ : E)
    {h : E → ℝ} (hh : Continuous h) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 < A) (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0) {R ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ * A < R) (hball : closedBall ξ R ⊆ U) :
    Integrable (fun z ↦ scaledRadialCutoffDeriv ξ φ ρ z.1 * h z.1) V.toMeasure ∧
    HasDerivAt (V.weightedCutoffMass ξ h φ)
      (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 * h z.1 ∂V.toMeasure) ρ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall ξ R).exists_bound_of_continuousOn hh.continuousOn
  exact V.hasDerivAt_integral_radialCutoff_of_radius ξ hφ hA hcutoff hρ hρR hball
    (hh.comp continuous_fst).aestronglyMeasurable (fun z hz ↦ hB z.1 hz)

theorem hasDerivAt_weightedCutoffNormalMass (V : Varifold n U) (ξ : E)
    {h : E → ℝ} (hh : Continuous h) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 < A) (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0) {R ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ * A < R) (hball : closedBall ξ R ⊆ U) :
    Integrable (fun z ↦ scaledRadialCutoffDeriv ξ φ ρ z.1 *
      ((‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) * h z.1)) V.toMeasure ∧
    HasDerivAt (V.weightedCutoffNormalMass ξ h φ)
      (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 *
        ((‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) * h z.1) ∂V.toMeasure) ρ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall ξ R).exists_bound_of_continuousOn hh.continuousOn
  apply V.hasDerivAt_integral_radialCutoff_of_radius ξ hφ hA hcutoff hρ hρR hball (B := B)
    ((measurable_ratio ξ).aestronglyMeasurable.mul
      (hh.comp continuous_fst).aestronglyMeasurable)
  intro z hz
  change ‖(‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) * h z.1‖ ≤ B
  rw [norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (ratio_nonneg z.2 ξ z.1)]
  exact (mul_le_mul_of_nonneg_right (ratio_le_one z.2 ξ z.1) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hB z.1 hz)

theorem integrable_weightedCutoff (V : Varifold n U) (ξ : E)
    {h : E → ℝ} (hh : Continuous h) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 < A) (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0) {R ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ * A < R) (hball : closedBall ξ R ⊆ U) :
    Integrable (fun z ↦ scaledRadialCutoff ξ φ ρ z.1 * h z.1) V.toMeasure := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall ξ R).exists_bound_of_continuousOn hh.continuousOn
  apply integrable_continuous_mul_of_finite_compact V.toMeasure
    ((isCompact_closedBall ξ R).prod isCompact_univ)
    (V.finite_on_compact _ (isCompact_closedBall ξ R) hball)
    (hφ.continuous.comp (by fun_prop)) ?_
    (hh.comp continuous_fst).aestronglyMeasurable (fun z hz ↦ hB z.1 hz.1)
  intro z hz
  have hz' : R < ‖z.1 - ξ‖ := by
    simpa only [mem_prod, mem_univ, and_true, mem_closedBall, dist_eq_norm, not_le] using hz
  apply hcutoff
  apply (le_div_iff₀ (sq_pos_of_pos hρ)).mpr
  nlinarith [(sq_lt_sq₀ (mul_pos hρ hA).le (norm_nonneg _)).mpr (hρR.trans hz')]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem weightedRadialVectorField_support (ξ : E)
    (h : E → ℝ) {φ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (weightedRadialVectorField ξ h φ ρ) ⊆ closedBall ξ (ρ * A) := by
  apply (closure_mono (Function.support_smul_subset_right h
    (squaredRadialVectorField ξ (fun t ↦ φ (t / ρ ^ 2))))).trans
  apply tsupport_squaredRadialVectorField_subset_closedBall ξ (mul_pos hρ hA).le
  intro t ht
  exact hcutoff _ ((le_div_iff₀ (sq_pos_of_pos hρ)).mpr (by nlinarith [ht]))

def weightedRadialGradientTerm (ξ : E) (h : E → ℝ)
    (φ : ℝ → ℝ) (ρ : ℝ) (z : E × Grassmannian n E) : ℝ :=
  scaledRadialCutoff ξ φ ρ z.1 * (fderiv ℝ h z.1) (z.2.starProjection (z.1 - ξ))

theorem weightedRadial_firstVariation_identity (V : Varifold n U) (ξ : E)
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 < A) (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0) {R ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ * A < R) (hball : closedBall ξ R ⊆ U) :
    Integrable (weightedRadialGradientTerm ξ h φ ρ) V.toMeasure ∧
    V.firstVariation (weightedRadialVectorField ξ h φ ρ) =
      n * V.weightedCutoffMass ξ h φ ρ -
        ρ * (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 * h z.1 ∂V.toMeasure) +
        ρ * (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 *
          ((‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) * h z.1) ∂V.toMeasure) +
        ∫ z, weightedRadialGradientTerm ξ h φ ρ z ∂V.toMeasure := by
  let X := weightedRadialVectorField ξ h φ ρ
  have hs := weightedRadialVectorField_support ξ h hA hcutoff hρ
  have hc : HasCompactSupport X :=
    (isCompact_closedBall ξ (ρ * A)).of_isClosed_subset (isClosed_tsupport _) hs
  have hdiv := V.integrable_tangentialDivergence X
    (contDiff_weightedRadialVectorField ξ hh hφ ρ) hc
    (hs.trans ((closedBall_subset_closedBall hρR.le).trans hball))
  have hI := V.integrable_weightedCutoff ξ hh.continuous hφ hA hcutoff hρ hρR hball
  have hI' := (V.hasDerivAt_weightedCutoffMass ξ hh.continuous hφ hA hcutoff hρ hρR hball).1
  have hJ' := (V.hasDerivAt_weightedCutoffNormalMass ξ hh.continuous hφ hA hcutoff hρ hρR hball).1
  let A := fun z : E × Grassmannian n E ↦
    n * (scaledRadialCutoff ξ φ ρ z.1 * h z.1) -
      ρ * (scaledRadialCutoffDeriv ξ φ ρ z.1 * h z.1) +
      ρ * (scaledRadialCutoffDeriv ξ φ ρ z.1 * ((‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) * h z.1))
  have hA : Integrable A V.toMeasure := ((hI.const_mul n).sub' (hI'.const_mul ρ)).add (hJ'.const_mul ρ)
  have hpoint : ∀ z : E × Grassmannian n E,
      tangentialDivergence X z.1 z.2 = A z + weightedRadialGradientTerm ξ h φ ρ z := by
    intro z
    exact tangentialDivergence_weightedRadialVectorField ξ z.1 z.2 hh hφ hρ.ne'
  have hG : Integrable (weightedRadialGradientTerm ξ h φ ρ) V.toMeasure := by
    refine (hdiv.sub' hA).congr (Eventually.of_forall fun z ↦ ?_)
    change tangentialDivergence X z.1 z.2 - A z = _
    rw [hpoint]
    ring
  refine ⟨hG, ?_⟩
  rw [firstVariation, integral_congr_ae (Eventually.of_forall hpoint), integral_add hA hG]
  change (∫ z, (n * (scaledRadialCutoff ξ φ ρ z.1 * h z.1) -
      ρ * (scaledRadialCutoffDeriv ξ φ ρ z.1 * h z.1)) +
      ρ * (scaledRadialCutoffDeriv ξ φ ρ z.1 * ((‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) * h z.1))
      ∂V.toMeasure) + _ = _
  rw [integral_add ((hI.const_mul n).sub' (hI'.const_mul ρ)) (hJ'.const_mul ρ),
    integral_sub (hI.const_mul n) (hI'.const_mul ρ)]
  simp only [integral_const_mul, weightedCutoffMass]

theorem hasDerivAt_normalized_weightedCutoffMass (V : Varifold n U) (ξ : E)
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 < A) (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0) {R ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ * A < R) (hball : closedBall ξ R ⊆ U) :
    HasDerivAt (fun t ↦ V.weightedCutoffMass ξ h φ t / t ^ n)
      (deriv (V.weightedCutoffNormalMass ξ h φ) ρ / ρ ^ n +
        ((∫ z, weightedRadialGradientTerm ξ h φ ρ z ∂V.toMeasure) -
          V.firstVariation (weightedRadialVectorField ξ h φ ρ)) / ρ ^ (n + 1)) ρ := by
  have hI := (V.hasDerivAt_weightedCutoffMass ξ hh.continuous hφ hA hcutoff hρ hρR hball).2
  have hJ := (V.hasDerivAt_weightedCutoffNormalMass ξ hh.continuous hφ hA hcutoff hρ hρR hball).2
  have hid := (V.weightedRadial_firstVariation_identity ξ hh hφ hA hcutoff hρ hρR hball).2
  have hd := hI.fun_div ((hasDerivAt_id ρ).pow n) (pow_ne_zero n hρ.ne')
  convert hd using 1
  · rfl
  · rw [hJ.deriv, hid]
    simp only [id_eq, mul_one, Pi.pow_apply]
    have hp : (n : ℝ) * ρ ^ (n - 1) * ρ = n * ρ ^ n := by
      cases n with
      | zero => simp
      | succ m => simp [pow_succ, mul_assoc]
    field_simp
    simp only [pow_succ]
    linear_combination (ρ ^ n * V.weightedCutoffMass ξ h φ ρ) * hp

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
