/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.StationaryMonotonicity

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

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


variable {U : Set E}

theorem hasDerivAt_cutoffMass {V : Varifold n U} (ξ : E)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 < A) (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0)
    {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ * A < R) (hball : closedBall ξ R ⊆ U) :
    HasDerivAt (V.cutoffMass ξ φ)
      (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 ∂V.toMeasure) ρ := by
  have h := (V.hasDerivAt_weightedCutoffMass ξ (h := fun _ ↦ 1) continuous_const hφ hA hcutoff
    hρ hρR hball).2
  change HasDerivAt (V.weightedCutoffMass ξ (fun _ ↦ 1) φ)
    (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 ∂V.toMeasure) ρ
  simpa only [mul_one] using h

def cutoffNormalMass (V : Varifold n U) (ξ : E) (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ z, scaledRadialCutoff ξ φ ρ z.1 * (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) ∂V.toMeasure

theorem cutoffMass_eq_weightedCutoffMass (V : Varifold n U) (ξ : E) (φ : ℝ → ℝ) (ρ : ℝ) :
    V.cutoffMass ξ φ ρ = V.weightedCutoffMass ξ (fun _ ↦ 1) φ ρ := rfl

theorem cutoffNormalMass_eq_weightedCutoffNormalMass (V : Varifold n U) (ξ : E)
    (φ : ℝ → ℝ) (ρ : ℝ) :
    V.cutoffNormalMass ξ φ ρ = V.weightedCutoffNormalMass ξ (fun _ ↦ 1) φ ρ := by
  simp [cutoffNormalMass, weightedCutoffNormalMass]

theorem hasDerivAt_cutoffNormalMass {V : Varifold n U} (ξ : E)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 < A) (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0)
    {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ * A < R) (hball : closedBall ξ R ⊆ U) :
    HasDerivAt (V.cutoffNormalMass ξ φ)
      (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 *
        (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) ∂V.toMeasure) ρ := by
  have h := (V.hasDerivAt_weightedCutoffNormalMass ξ (h := fun _ ↦ 1) continuous_const hφ hA
    hcutoff hρ hρR hball).2
  have hfn : V.weightedCutoffNormalMass ξ (fun _ ↦ 1) φ = V.cutoffNormalMass ξ φ := by
    funext t
    exact (cutoffNormalMass_eq_weightedCutoffNormalMass V ξ φ t).symm
  rw [hfn] at h
  simpa only [mul_one] using h

theorem cutoffMass_deriv_identity {V : Varifold n U} {ξ : E} {R : ℝ}
    (hV : V.stationaryOn (ball ξ R)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 < A) (hcutoff : ∀ t, A ^ 2 ≤ t → φ t = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ * A < R) (hball : closedBall ξ R ⊆ U) :
    n * V.cutoffMass ξ φ ρ - ρ * deriv (V.cutoffMass ξ φ) ρ =
      -ρ * deriv (V.cutoffNormalMass ξ φ) ρ := by
  have hI := hasDerivAt_cutoffMass (V := V) ξ hφ hA hcutoff hρ hρR hball
  have hJ := hasDerivAt_cutoffNormalMass (V := V) ξ hφ hA hcutoff hρ hρR hball
  have hd := V.hasDerivAt_normalized_weightedCutoffMass ξ (h := fun _ ↦ 1) contDiff_const
    hφ hA hcutoff hρ hρR hball
  have hzero : V.firstVariation (weightedRadialVectorField ξ (fun _ ↦ 1) φ ρ) = 0 := by
    have hs := weightedRadialVectorField_support ξ (fun _ ↦ 1) hA hcutoff hρ
    exact hV ⟨_, contDiff_weightedRadialVectorField ξ contDiff_const hφ ρ,
      (isCompact_closedBall ξ (ρ * A)).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans ((closedBall_subset_closedBall hρR.le).trans hball)⟩
      (hs.trans (closedBall_subset_ball hρR))
  have hG : (∫ z, weightedRadialGradientTerm ξ (fun _ ↦ 1) φ ρ z ∂V.toMeasure) = 0 := by
    simp [weightedRadialGradientTerm]
  have hd' : HasDerivAt (fun t ↦ V.cutoffMass ξ φ t / t ^ n)
      ((∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 *
        (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) ∂V.toMeasure) / ρ ^ n) ρ := by
    have hfn : V.weightedCutoffNormalMass ξ (fun _ ↦ 1) φ = V.cutoffNormalMass ξ φ := by
      funext t
      exact (cutoffNormalMass_eq_weightedCutoffNormalMass V ξ φ t).symm
    have hd0 := hd
    rw [hfn, hJ.deriv, hzero, hG] at hd0
    change HasDerivAt (fun t ↦ V.weightedCutoffMass ξ (fun _ ↦ 1) φ t / t ^ n)
      ((∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 *
        (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) ∂V.toMeasure) / ρ ^ n) ρ
    simpa only [cutoffMass_eq_weightedCutoffMass, zero_div, sub_self, add_zero] using hd0
  have hdiv : HasDerivAt (fun t ↦ V.cutoffMass ξ φ t / t ^ n)
      (((∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 ∂V.toMeasure) * ρ ^ n -
        V.cutoffMass ξ φ ρ * (n * ρ ^ (n - 1) * 1)) / (ρ ^ n) ^ 2) ρ := by
    simpa only [Pi.pow_apply, id_eq] using
      hI.fun_div ((hasDerivAt_id ρ).pow n) (pow_ne_zero n hρ.ne')
  have hEq := hd'.unique hdiv
  rw [hI.deriv, hJ.deriv]
  have hp : ρ ≠ 0 := hρ.ne'
  field_simp [hp] at hEq
  rcases n with _ | m
  · simp only [pow_zero, Nat.zero_sub, mul_one, Nat.cast_zero, zero_mul, zero_sub] at hEq ⊢
    have hJs : (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 * (‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2)
        ∂V.toMeasure) = ∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 ∂V.toMeasure := by
      have hEq' : (∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 *
          ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2 ∂V.toMeasure) =
          ∫ z, scaledRadialCutoffDeriv ξ φ ρ z.1 ∂V.toMeasure := by simpa using hEq
      rw [← hEq']
      congr 1
      funext z
      rw [mul_div_assoc]
    rw [hJs]
    ring
  · simp only [Nat.add_sub_cancel] at hEq
    rw [pow_succ] at hEq
    have hpos : (ρ : ℝ) ^ m ≠ 0 := pow_ne_zero m hp
    field_simp [hpos] at hEq
    field_simp [hpos]
    linarith [hEq]

def hasStationaryMonotonicity (V : Varifold n U) (ξ : E) (R : ℝ) : Prop :=
  ∀ ⦃σ ρ : ℝ⦄ (hσ : 0 < σ) (hσρ : σ ≤ ρ) (_hρ : ρ < R),
    V.normalizedBallMass ξ σ hσ + V.annularMonotonicityDefect ξ σ hσ ρ =
      V.normalizedBallMass ξ ρ (hσ.trans_le hσρ)

theorem stationaryOn.hasStationaryMonotonicity {V : Varifold n U} {ξ : E} {R : ℝ}
    (hV : V.stationaryOn (ball ξ R)) (hball : closedBall ξ R ⊆ U) :
    V.hasStationaryMonotonicity ξ R := by
  intro σ ρ hσ hσρ hρ
  exact stationaryOn.stationaryMonotonicity (V := V) hV hball hσ hσρ hρ

theorem monotonicityDefect_eq_zero {V : Varifold n U} {ξ : E} {R σ ρ : ℝ}
    (h : V.hasStationaryMonotonicity ξ R)
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρ : ρ < R) (hball : closedBall ξ σ ⊆ U)
    (heq : V.normalizedBallMass ξ σ hσ = V.normalizedBallMass ξ ρ (hσ.trans_le hσρ)) :
    V.annularMonotonicityDefect ξ σ hσ ρ = 0 := by
  have hid := h hσ hσρ hρ
  rw [← heq] at hid
  let a := V.normalizedBallMass ξ σ hσ
  let b := V.annularMonotonicityDefect ξ σ hσ ρ
  have ha : a ≠ ⊤ := V.normalizedBallMass_ne_top ξ hσ hball
  have hb : b ≠ ⊤ := by
    intro hb
    have : (⊤ : ℝ≥0∞) = a := by simpa [a, b, hb] using hid
    exact ha this.symm
  have hreal := congrArg ENNReal.toReal hid
  rw [ENNReal.toReal_add ha hb] at hreal
  have hb0 : b.toReal = 0 := by linarith
  exact (ENNReal.toReal_eq_zero_iff b).mp hb0 |>.resolve_right hb

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
