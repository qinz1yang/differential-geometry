/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.Monotone
public import DifferentialGeometry.Analysis.Calculus.AnnularCutoff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

open Filter Function MeasureTheory Metric Set
open DifferentialGeometry.Analysis.Calculus
open scoped ENNReal MeasureTheory Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Varifold

variable {U : Set E}

def squaredRadialVectorField (ξ : E) (η : ℝ → ℝ) (x : E) : E :=
  η (‖x - ξ‖ ^ 2) • (x - ξ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem contDiff_squaredRadialVectorField (ξ : E) {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) :
    ContDiff ℝ 1 (squaredRadialVectorField ξ η) := by
  have hsub : ContDiff ℝ 1 (fun x : E ↦ x - ξ) := contDiff_id.sub contDiff_const
  exact (hη.comp (hsub.norm_sq ℝ)).smul hsub

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem tsupport_squaredRadialVectorField_subset_closedBall
    (ξ : E) {R : ℝ} (hR : 0 ≤ R) {η : ℝ → ℝ}
    (hcutoff : ∀ t, R ^ 2 ≤ t → η t = 0) :
    tsupport (squaredRadialVectorField ξ η) ⊆ closedBall ξ R := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hball
  have hnorm : R < ‖x - ξ‖ := by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hball
  have hzero : η (‖x - ξ‖ ^ 2) = 0 :=
    hcutoff _ (by nlinarith [norm_nonneg (x - ξ)])
  exact hx (by simp [squaredRadialVectorField, hzero])

omit [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_squaredRadialVectorField
    (ξ : E) {R : ℝ} (hR : 0 ≤ R) {η : ℝ → ℝ}
    (hcutoff : ∀ t, R ^ 2 ≤ t → η t = 0) :
    HasCompactSupport (squaredRadialVectorField ξ η) := by
  exact (isCompact_closedBall ξ R).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_squaredRadialVectorField_subset_closedBall ξ hR hcutoff)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem hasFDerivAt_squaredRadialVectorField
    (ξ x : E) {η : ℝ → ℝ} {η' : ℝ}
    (hη : HasDerivAt η η' (‖x - ξ‖ ^ 2)) :
    HasFDerivAt (squaredRadialVectorField ξ η)
      (η (‖x - ξ‖ ^ 2) • ContinuousLinearMap.id ℝ E +
        (2 * η') • (innerSL ℝ (x - ξ)).smulRight (x - ξ)) x := by
  have hsub : HasFDerivAt (fun y : E ↦ y - ξ) (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_sub_const ξ
  have hsq := hsub.norm_sq
  have hηComp := hη.comp_hasFDerivAt x hsq
  convert hηComp.smul hsub using 1
  · rfl
  · ext w
    simp [mul_smul]
    module

omit [MeasurableSpace E] [BorelSpace E] in
private theorem trace_starProjection (P : Submodule ℝ E) :
    LinearMap.trace ℝ E P.starProjection.toLinearMap =
      (Module.finrank ℝ P : ℝ) := by
  rw [Submodule.starProjection, ContinuousLinearMap.toLinearMap_comp]
  rw [LinearMap.trace_comp_comm']
  have hcomp : P.orthogonalProjectionOnto.toLinearMap.comp P.subtypeL.toLinearMap =
      LinearMap.id := by
    ext x
    simp
  rw [hcomp, LinearMap.trace_id]

omit [MeasurableSpace E] [BorelSpace E] in
theorem trace_radialEndomorphism (P : Submodule ℝ E) (a b : ℝ)
    (f : E →L[ℝ] ℝ) (v : E) :
    LinearMap.trace ℝ E
        (((a • ContinuousLinearMap.id ℝ E) + b • f.smulRight v).toLinearMap.comp
          P.starProjection.toLinearMap) =
      a * (Module.finrank ℝ P : ℝ) + b * f (P.starProjection v) := by
  change LinearMap.trace ℝ E
      (((a • LinearMap.id) + b • f.toLinearMap.smulRight v).comp
        P.starProjection.toLinearMap) = _
  have hcomp :
      (((a • LinearMap.id) + b • f.toLinearMap.smulRight v).comp
          P.starProjection.toLinearMap) =
        a • P.starProjection.toLinearMap +
          b • (f.toLinearMap.comp P.starProjection.toLinearMap).smulRight v := by
    ext w
    simp
  rw [hcomp, map_add, map_smul, map_smul, LinearMap.trace_smulRight,
    trace_starProjection]
  simp

namespace Grassmannian

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_projection_sq_eq_sub (S : Grassmannian n E) (ξ y : E) :
    ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 - ‖S.normalProjection (y - ξ)‖ ^ 2 := by
  have h := S.toSubmodule.norm_sq_eq_add_norm_sq_starProjection (y - ξ)
  change ‖y - ξ‖ ^ 2 = ‖S.starProjection (y - ξ)‖ ^ 2 +
    ‖S.normalProjection (y - ξ)‖ ^ 2 at h
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_project_eq_sq_mul_ratio (S : Grassmannian n E) (ξ y : E) :
    ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 * (1 - ‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2) := by
  by_cases hy : y = ξ
  · simp [hy]
  have h : ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 - ‖S.normalProjection (y - ξ)‖ ^ 2 := S.norm_projection_sq_eq_sub ξ y
  rw [h]
  field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_squaredRadialScalar (ξ : E) {R : ℝ} (hR : 0 ≤ R)
    {η : ℝ → ℝ} (hcutoff : ∀ t, R ^ 2 ≤ t → η t = 0) :
    HasCompactSupport (fun x : E ↦ η (‖x - ξ‖ ^ 2)) := by
  refine (isCompact_closedBall ξ R).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hxR
  have hr : R < ‖x - ξ‖ := by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hxR
  exact hx (hcutoff _ (by nlinarith [norm_nonneg (x - ξ)]))

end Grassmannian

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_squaredRadialVectorField
    (ξ x : E) (S : Grassmannian n E) {η : ℝ → ℝ} {η' : ℝ}
    (hη : HasDerivAt η η' (‖x - ξ‖ ^ 2)) :
    tangentialDivergence (squaredRadialVectorField ξ η) x S =
      n * η (‖x - ξ‖ ^ 2) +
        2 * η' * ‖S.starProjection (x - ξ)‖ ^ 2 := by
  rw [tangentialDivergence,
    (hasFDerivAt_squaredRadialVectorField ξ x hη).fderiv,
    show S.starProjection = S.toSubmodule.starProjection from rfl,
    trace_radialEndomorphism]
  have hinner : inner ℝ (x - ξ) (S.toSubmodule.starProjection (x - ξ)) =
      ‖S.toSubmodule.starProjection (x - ξ)‖ ^ 2 := by
    rw [real_inner_comm]
    simpa using (Submodule.re_inner_starProjection_eq_normSq (K := S.toSubmodule) (x - ξ))
  rw [S.finrank_eq, innerSL_apply_apply, hinner]
  simp only [mul_assoc]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_squaredRadialVectorField_normal
    (ξ x : E) (S : Grassmannian n E) {η : ℝ → ℝ} {η' : ℝ}
    (hη : HasDerivAt η η' (‖x - ξ‖ ^ 2)) :
    tangentialDivergence (squaredRadialVectorField ξ η) x S =
      n * η (‖x - ξ‖ ^ 2) +
        2 * η' * ‖x - ξ‖ ^ 2 *
          (1 - ‖S.normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2) := by
  rw [tangentialDivergence_squaredRadialVectorField ξ x S hη, S.norm_project_eq_sq_mul_ratio ξ x]
  ring

theorem deriv_eq_zero_of_cutoff {η : ℝ → ℝ} {a t : ℝ}
    (hcutoff : ∀ s, a ≤ s → η s = 0) (ht : a < t) : deriv η t = 0 := by
  have hzero : η =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact hcutoff s hs.le
  exact hzero.deriv_eq.trans (deriv_const t 0)

omit [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_squaredRadialScalar_deriv (ξ : E) {R : ℝ} (hR : 0 ≤ R)
    {η : ℝ → ℝ} (hcutoff : ∀ t, R ^ 2 ≤ t → η t = 0) :
    HasCompactSupport (fun x : E ↦ deriv η (‖x - ξ‖ ^ 2)) := by
  refine (isCompact_closedBall ξ R).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hxR
  have hr : R < ‖x - ξ‖ := by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hxR
  exact hx (deriv_eq_zero_of_cutoff hcutoff (by nlinarith [norm_nonneg (x - ξ)]))

def scaledRadialCutoff (ξ : E) (φ : ℝ → ℝ) (ρ : ℝ) (x : E) : ℝ :=
  φ (‖x - ξ‖ ^ 2 / ρ ^ 2)

def scaledRadialCutoffDeriv (ξ : E) (φ : ℝ → ℝ) (ρ : ℝ) (x : E) : ℝ :=
  (-2 * ‖x - ξ‖ ^ 2 / ρ ^ 3) * deriv φ (‖x - ξ‖ ^ 2 / ρ ^ 2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem hasDerivAt_scaledRadialCutoff (ξ x : E) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun t ↦ scaledRadialCutoff ξ φ t x)
      (scaledRadialCutoffDeriv ξ φ ρ x) ρ := by
  have hquot : HasDerivAt (fun t : ℝ ↦ ‖x - ξ‖ ^ 2 / t ^ 2)
      (-2 * ‖x - ξ‖ ^ 2 / ρ ^ 3) ρ := by
    convert (hasDerivAt_const ρ (‖x - ξ‖ ^ 2)).fun_div
      ((hasDerivAt_id ρ).pow 2) (pow_ne_zero 2 hρ) using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
        pow_one, mul_one, zero_mul, zero_sub]
      field_simp
  have h := ((hφ.differentiable (by simp) _).hasDerivAt).comp ρ hquot
  convert h using 1
  · rfl
  · simp only [scaledRadialCutoffDeriv]
    ring

def monotonicityCutoff (ε t : ℝ) : ℝ :=
  cutoffProfile ((t - 1) / ε)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem contDiff_monotonicityCutoff (ε : ℝ) :
    ContDiff ℝ 1 (monotonicityCutoff ε) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ ↦ cutoffProfile ((t - 1) / ε)) :=
    cutoffProfile_contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)
  exact h.of_le (m := (1 : WithTop ℕ∞)) (by simp)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem monotonicityCutoff_mem_Icc (ε t : ℝ) :
    monotonicityCutoff ε t ∈ Icc 0 1 :=
  cutoffProfile_mem_Icc _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem monotonicityCutoff_antitone {ε : ℝ} (hε : 0 < ε) :
    Antitone (monotonicityCutoff ε) := by
  intro s t hst
  exact cutoffProfile_antitone (div_le_div_of_nonneg_right (sub_le_sub_right hst 1) hε.le)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem monotonicityCutoff_one {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 1) :
    monotonicityCutoff ε t = 1 :=
  cutoffProfile_eq_one (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hε.le)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem monotonicityCutoff_zero {ε t : ℝ} (hε : 0 < ε) (ht : 1 + ε ≤ t) :
    monotonicityCutoff ε t = 0 :=
  cutoffProfile_eq_zero ((one_le_div hε).mpr (by linarith))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem monotonicityCutoff_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∀ t, (1 + ε) ^ 2 ≤ t → monotonicityCutoff ε t = 0 := by
  intro t ht
  apply monotonicityCutoff_zero hε
  nlinarith [sq_nonneg ε]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem deriv_monotonicityCutoff_eq_zero_below_one {ε t : ℝ}
    (hε : 0 < ε) (ht : t < 1) : deriv (monotonicityCutoff ε) t = 0 := by
  have heq : monotonicityCutoff ε =ᶠ[𝓝 t] fun _ ↦ 1 := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact monotonicityCutoff_one hε hs.le
  exact heq.deriv_eq.trans (deriv_const t 1)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem tendsto_monotonicityCutoff (t : ℝ) :
    Tendsto (fun ε ↦ monotonicityCutoff ε t) (𝓝[>] (0 : ℝ))
      (𝓝 ((Iic 1).indicator (fun _ : ℝ ↦ 1) t)) := by
  classical
  by_cases ht : t ≤ 1
  · simp only [indicator_apply, mem_Iic, ht, ite_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (monotonicityCutoff_one hε ht).symm
  · simp only [indicator_apply, mem_Iic, ht, ite_false]
    apply tendsto_const_nhds.congr'
    have hδ : 0 < t - 1 := by linarith
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hδ).filter_mono inf_le_left] with ε hε hsmall
    exact (monotonicityCutoff_zero hε (by linarith)).symm

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem tendsto_scaledRadialCutoff (ξ x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε ↦ scaledRadialCutoff ξ (monotonicityCutoff ε) ρ x)
      (𝓝[>] (0 : ℝ)) (𝓝 ((closedBall ξ ρ).indicator (fun _ : E ↦ 1) x)) := by
  have hmem : ‖x - ξ‖ ^ 2 / ρ ^ 2 ≤ 1 ↔ x ∈ closedBall ξ ρ := by
    rw [div_le_one (sq_pos_of_pos hρ), mem_closedBall, dist_eq_norm]
    exact sq_le_sq₀ (norm_nonneg _) hρ.le
  have heq : (Iic 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) (‖x - ξ‖ ^ 2 / ρ ^ 2) =
      (closedBall ξ ρ).indicator (fun _ : E ↦ (1 : ℝ)) x := by
    classical
    by_cases hx : x ∈ closedBall ξ ρ
    · rw [indicator_of_mem (show ‖x - ξ‖ ^ 2 / ρ ^ 2 ∈ Iic 1 from hmem.mpr hx),
        indicator_of_mem hx]
    · rw [indicator_of_notMem (show ‖x - ξ‖ ^ 2 / ρ ^ 2 ∉ Iic 1 from
        fun h ↦ hx (hmem.mp h)), indicator_of_notMem hx]
  rw [← heq]
  exact tendsto_monotonicityCutoff (‖x - ξ‖ ^ 2 / ρ ^ 2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem scaledRadialCutoffDeriv_nonneg (ξ x : E) {φ : ℝ → ℝ}
    (hφ : Antitone φ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ scaledRadialCutoffDeriv ξ φ ρ x := by
  apply mul_nonneg_of_nonpos_of_nonpos _ hφ.deriv_nonpos
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (pow_pos hρ 3).le

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem scaledRadialCutoffDeriv_support (ξ x : E) {ε ρ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ)
    (hne : scaledRadialCutoffDeriv ξ (monotonicityCutoff ε) ρ x ≠ 0) :
    ρ ≤ ‖x - ξ‖ ∧ ‖x - ξ‖ ≤ (1 + ε) * ρ := by
  constructor
  · by_contra h
    have hr : ‖x - ξ‖ < ρ := lt_of_not_ge h
    have ht : ‖x - ξ‖ ^ 2 / ρ ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos hρ)]
      exact (sq_lt_sq₀ (norm_nonneg _) hρ.le).mpr hr
    exact hne (by simp [scaledRadialCutoffDeriv,
      deriv_monotonicityCutoff_eq_zero_below_one hε ht])
  · by_contra h
    have hr : (1 + ε) * ρ < ‖x - ξ‖ := lt_of_not_ge h
    have ht : (1 + ε) ^ 2 < ‖x - ξ‖ ^ 2 / ρ ^ 2 := by
      apply (lt_div_iff₀ (sq_pos_of_pos hρ)).mpr
      have hs := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hr
      nlinarith [hs]
    exact hne (by simp [scaledRadialCutoffDeriv,
      deriv_eq_zero_of_cutoff (monotonicityCutoff_cutoff hε) ht])

omit [BorelSpace E] in
theorem isStationary.integral_tangentialDivergence_eq_zero {V : Varifold n U}
    (hV : V.isStationary) {X : E → E}
    (hX : ContDiff ℝ 1 X) (hcompact : HasCompactSupport X)
    (hsupport : tsupport X ⊆ U) :
    ∫ z : E × Grassmannian n E, tangentialDivergence X z.1 z.2 ∂V.toMeasure = 0 := by
  have h := (V.isStationary_iff).mp hV X hX hcompact hsupport
  simpa only [firstVariation] using h

omit [BorelSpace E] in
theorem integral_squaredRadial_tangential_eq_zero {V : Varifold n U}
    (hV : V.isStationary) (ξ : E)
    {η η' : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hη' : ∀ t, HasDerivAt η (η' t) t)
    (hcompact : HasCompactSupport (squaredRadialVectorField ξ η))
    (hsupport : tsupport (squaredRadialVectorField ξ η) ⊆ U) :
    ∫ z : E × Grassmannian n E, (n * η (‖z.1 - ξ‖ ^ 2) +
        2 * η' (‖z.1 - ξ‖ ^ 2) * ‖z.2.starProjection (z.1 - ξ)‖ ^ 2) ∂V.toMeasure = 0 := by
  have hpoint : (fun z : E × Grassmannian n E ↦ n * η (‖z.1 - ξ‖ ^ 2) +
      2 * η' (‖z.1 - ξ‖ ^ 2) * ‖z.2.starProjection (z.1 - ξ)‖ ^ 2) =
      fun z ↦ tangentialDivergence (squaredRadialVectorField ξ η) z.1 z.2 := by
    funext z
    exact (tangentialDivergence_squaredRadialVectorField ξ z.1 z.2
      (hη' (‖z.1 - ξ‖ ^ 2))).symm
  rw [hpoint]
  exact isStationary.integral_tangentialDivergence_eq_zero hV
    (contDiff_squaredRadialVectorField ξ hη) hcompact hsupport

omit [BorelSpace E] in
theorem integral_squaredRadial_eq_zero_of_cutoff {V : Varifold n U}
    (hV : V.isStationary) (ξ : E)
    {R : ℝ} (hR : 0 ≤ R) (hball : closedBall ξ R ⊆ U)
    {η η' : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hη' : ∀ t, HasDerivAt η (η' t) t)
    (hcutoff : ∀ t, R ^ 2 ≤ t → η t = 0) :
    ∫ z : E × Grassmannian n E, (n * η (‖z.1 - ξ‖ ^ 2) +
        2 * η' (‖z.1 - ξ‖ ^ 2) * ‖z.2.starProjection (z.1 - ξ)‖ ^ 2) ∂V.toMeasure = 0 :=
  integral_squaredRadial_tangential_eq_zero hV ξ hη hη'
    (hasCompactSupport_squaredRadialVectorField ξ hR hcutoff)
    ((tsupport_squaredRadialVectorField_subset_closedBall ξ hR hcutoff).trans hball)

def meanCurvaturePairing (V : Varifold n U) (X H : E → E) : ℝ :=
  ∫ x, inner ℝ (X x) (H x) ∂V.weight

def hasGeneralizedMeanCurvatureIn (V : Varifold n U) (W : Set E) (H : E → E) : Prop :=
  LocallyIntegrableOn H W V.weight ∧
    ∀ X : TestVectorField (E := E) W,
      V.firstVariation X = -V.meanCurvaturePairing X H

omit [BorelSpace E] in
theorem hasGeneralizedMeanCurvature_zero_iff (V : Varifold n U) :
    V.hasGeneralizedMeanCurvatureIn U 0 ↔ V.isStationary := by
  constructor
  · intro h X
    simpa [meanCurvaturePairing] using h.2 X
  · intro h
    constructor
    · intro x hx
      exact integrableAtFilter_zero
    · intro X
      simpa [meanCurvaturePairing] using h X

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
