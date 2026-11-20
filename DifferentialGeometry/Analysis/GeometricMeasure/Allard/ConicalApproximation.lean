/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltExcessDecayAtOrigin
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Basic

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private theorem mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ = b := one_mul b
    _ ≤ 1 := hb

private abbrev Amb (n ℓ : ℕ) := EuclideanSpace ℝ (Fin (n + ℓ))
private def HasTangentDivergence {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ))
    (H : Amb n ℓ → Amb n ℓ) : Prop :=
  ∀ X : Amb n ℓ → Amb n ℓ, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ U →
    ∫ x, LinearMap.trace ℝ (Amb n ℓ)
        ((fderiv ℝ X x).toLinearMap.comp (p x).toLinearMap) ∂V.weight =
      -∫ x, inner ℝ (X x) (H x) ∂V.weight

private theorem exists_tangentProjection_divergence {n ℓ : ℕ}
    {U : Set (Amb n ℓ)} {M : Set (Amb n ℓ)} {θ : Amb n ℓ → ℝ}
    {H : Amb n ℓ → Amb n ℓ} (V : Varifold n U)
    (hV : V.isVarifoldOf M θ) (hH : V.hasMeanCurvature H) :
    ∃ p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ),
      AEStronglyMeasurable p V.weight ∧
      (∀ᵐ x ∂V.weight, ∃ T : Submodule ℝ (Amb n ℓ),
        Module.finrank ℝ T = n ∧ p x = T.starProjection) ∧
      (∀ x, ∃ T : Submodule ℝ (Amb n ℓ), p x = T.starProjection) ∧
      HasTangentDivergence V p H := by
  classical
  obtain ⟨P, hPm, hPt, hVM⟩ := hV.exists_aemeasurable_toMeasure_eq_map
  let p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ) := fun x => (P x).toSubmodule.starProjection
  have hp_meas : AEStronglyMeasurable p V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPm.aestronglyMeasurable
  have hp_plane : ∀ᵐ x ∂V.weight, ∃ T : Submodule ℝ (Amb n ℓ),
      Module.finrank ℝ T = n ∧ p x = T.starProjection := by
    filter_upwards [hV.ae_of_ae_restrict hPt] with x hx
    exact ⟨(P x).toSubmodule, (P x).finrank_eq, rfl⟩
  have hp_proj : ∀ x, ∃ T : Submodule ℝ (Amb n ℓ), p x = T.starProjection :=
    fun x => ⟨(P x).toSubmodule, rfl⟩
  have hp_div : HasTangentDivergence V p H := by
    intro X hX hXc hXs
    have hfv := hH.2 ⟨X, hX, hXc, hXs⟩
    rw [Varifold.firstVariation] at hfv
    have hIntEq : (fun x => LinearMap.trace ℝ (Amb n ℓ)
        ((fderiv ℝ X x).toLinearMap.comp (p x).toLinearMap))
        =ᵐ[V.weight] (fun x => tangentialDivergence X x (P x)) := by
      filter_upwards with x
      rfl
    refine (integral_congr_ae hIntEq).trans ?_
    refine (integral_toMeasure_eq_of_eq_map hPm hVM
      (fun z : Amb n ℓ × Grassmannian n (Amb n ℓ) =>
        tangentialDivergence X z.1 z.2)).symm.trans ?_
    exact hfv
  exact ⟨p, hp_meas, hp_plane, hp_proj, hp_div⟩


private theorem conicalFirstVariation : ∀ {n ℓ : ℕ} (_hn : 1 ≤ n) {U : Set (Amb n ℓ)} (V : Varifold n U) (p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ)) (H : Amb n ℓ → Amb n ℓ) (_hLoc : LocallyIntegrableOn H U V.weight) (_hdiv : HasTangentDivergence V p H) (_hT1 : AEStronglyMeasurable p V.weight) (_hT2 : ∀ᵐ x ∂V.weight, ∃ P : Submodule ℝ (Amb n ℓ), Module.finrank ℝ P = n ∧ p x = P.starProjection) (_hPx : ∀ x, ‖x - p x x‖ ≤ ‖x‖) (g : Amb n ℓ → ℝ) (β τ : ℝ) (_hg : ContDiff ℝ 1 g) (_hgs : tsupport g ⊆ closedBall 0 β) (_hβU : closedBall (0 : Amb n ℓ) β ⊆ U) (_hτ : 0 < τ) (_hτ1 : τ ≤ 1),
    ∫ x, ((τ ^ n)⁻¹ * g (τ⁻¹ • x) - g x) ∂V.weight =
          ∫ x, (∫ s in (1 : ℝ)..τ⁻¹, s ^ n * fderiv ℝ g (s • x) (x - p x x)) ∂V.weight -
          ∫ x, (∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x)) * inner ℝ x (H x) ∂V.weight := by
  intro n ℓ hn U V p H hLoc hdiv hT1 hT2 hPx g β τ hg hgs hβU hτ hτ1
  have hτ1' : (1 : ℝ) ≤ τ⁻¹ := one_le_inv_iff₀.2 ⟨hτ, hτ1⟩
  have hn0 : n ≠ 0 := by omega
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hgcs : HasCompactSupport g :=
    (isCompact_closedBall (0 : Amb n ℓ) β).of_isClosed_subset (isClosed_tsupport g) hgs
  obtain ⟨Cg, hCg⟩ := hg.continuous.bounded_above_of_compact_support hgcs
  obtain ⟨Cg', hCg'⟩ := hg'c.bounded_above_of_compact_support (hgcs.fderiv ℝ)
  have hg0 : ∀ y : Amb n ℓ, β < ‖y‖ → g y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hy'
    have := hgs hy'
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hg'0 : ∀ y : Amb n ℓ, β < ‖y‖ → fderiv ℝ g y = 0 := by
    intro y hy
    apply fderiv_of_notMem_tsupport
    intro hy'
    have := hgs hy'
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hsx : ∀ (s : ℝ) (x : Amb n ℓ), 1 ≤ s → ‖x‖ ≤ ‖s • x‖ := by
    intro s x hs
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg x]
  set F : Amb n ℓ → ℝ := fun x => ∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x) with hFdef
  set F' : Amb n ℓ → (Amb n ℓ →L[ℝ] ℝ) :=
    fun x => ∫ s in (1 : ℝ)..τ⁻¹, (s ^ n) • fderiv ℝ g (s • x) with hF'def
  have hF'int : ∀ x, IntervalIntegrable (fun s : ℝ => (s ^ n) • fderiv ℝ g (s • x)) volume 1 τ⁻¹ := by
    intro x
    apply Continuous.intervalIntegrable
    exact (continuous_pow n).smul (hg'c.comp (continuous_id.smul continuous_const))
  have hFderiv : ∀ x, HasFDerivAt F (F' x) x := by
    intro x
    have hpt : ∀ (s : ℝ) (y : Amb n ℓ), HasFDerivAt (fun y => s ^ (n - 1) * g (s • y))
        ((s ^ n) • fderiv ℝ g (s • y)) y := by
      intro s y
      have h1 : HasFDerivAt (fun y : Amb n ℓ => s • y) (s • ContinuousLinearMap.id ℝ (Amb n ℓ)) y :=
        (hasFDerivAt_id y).const_smul s
      have h2 := ((hgd (s • y)).hasFDerivAt.comp y h1).const_mul (s ^ (n - 1))
      refine h2.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
        Function.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
      rw [← pow_sub_one_mul hn0 s]
      ring
    have hIoc : ∀ y : Amb n ℓ, F y = ∫ s in Ioc (1 : ℝ) τ⁻¹, s ^ (n - 1) * g (s • y) :=
      fun y => intervalIntegral.integral_of_le hτ1'
    have hIoc' : F' x = ∫ s in Ioc (1 : ℝ) τ⁻¹, (s ^ n) • fderiv ℝ g (s • x) :=
      intervalIntegral.integral_of_le hτ1'
    have hFeq : F = fun y => ∫ s in Ioc (1 : ℝ) τ⁻¹, s ^ (n - 1) * g (s • y) := funext hIoc
    rw [hFeq, hIoc']
    have hfin : volume (Ioc (1 : ℝ) τ⁻¹) < ⊤ := measure_Ioc_lt_top
    have : IsFiniteMeasure (volume.restrict (Ioc (1 : ℝ) τ⁻¹)) := isFiniteMeasure_restrict.2 hfin.ne
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioc (1 : ℝ) τ⁻¹)) (F := fun y s => s ^ (n - 1) * g (s • y))
      (F' := fun y s => (s ^ n) • fderiv ℝ g (s • y)) (x₀ := x) (s := univ)
      (bound := fun _ => (τ⁻¹) ^ n * Cg') Filter.univ_mem
      (Eventually.of_forall fun y => (Continuous.aestronglyMeasurable (by fun_prop)))
      ?_ ?_ ?_ (integrable_const _) ?_
    · exact (Continuous.integrableOn_Ioc (by fun_prop))
    · exact Continuous.aestronglyMeasurable
        ((continuous_pow n).smul (hg'c.comp (continuous_id.smul continuous_const)))
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs y _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (by linarith [hs.1])]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith [hs.1]) hs.2 n) (hCg' _)
        (norm_nonneg _) (pow_nonneg (by linarith [hτ1']) n)
    · exact Eventually.of_forall fun s y _ => hpt s y
  have hF'cont : Continuous F' := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x s => (s ^ n) • fderiv ℝ g (s • x))
    exact ((continuous_pow n).comp continuous_snd).smul
      (hg'c.comp (continuous_snd.smul continuous_fst))
  have hFcd : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hFderiv x).differentiableAt, ?_⟩
    have : fderiv ℝ F = F' := funext fun x => (hFderiv x).fderiv
    rw [this]; exact hF'cont
  set X : Amb n ℓ → Amb n ℓ := fun x => F x • x with hXdef
  have hXcd : ContDiff ℝ 1 X := hFcd.smul contDiff_id
  have hXderiv : ∀ x, HasFDerivAt X
      (F x • ContinuousLinearMap.id ℝ (Amb n ℓ) + (F' x).smulRight x) x :=
    fun x => (hFderiv x).smul (hasFDerivAt_id x)
  have hF0 : ∀ x : Amb n ℓ, β < ‖x‖ → F x = 0 := by
    intro x hx
    simp only [hFdef]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s hs
    rw [uIcc_of_le hτ1'] at hs
    simp only
    rw [hg0 _ (lt_of_lt_of_le hx (hsx s x hs.1)), mul_zero]
  have hF'0 : ∀ x : Amb n ℓ, β < ‖x‖ → F' x = 0 := by
    intro x hx
    simp only [hF'def]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : Amb n ℓ →L[ℝ] ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro s hs
    rw [uIcc_of_le hτ1'] at hs
    simp only
    rw [hg'0 _ (lt_of_lt_of_le hx (hsx s x hs.1)), smul_zero]
  have hXsupp : tsupport X ⊆ closedBall 0 β := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    exact hx (by simp only [hXdef, hF0 x h, zero_smul])
  have hXcs : HasCompactSupport X :=
    (isCompact_closedBall 0 β).of_isClosed_subset (isClosed_tsupport X) hXsupp
  have key := hdiv X hXcd hXcs (hXsupp.trans hβU)
  have htrP : ∀ P : Submodule ℝ (Amb n ℓ),
      LinearMap.trace ℝ (Amb n ℓ) P.starProjection.toLinearMap = (Module.finrank ℝ P : ℝ) := by
    intro P
    rw [Submodule.starProjection, ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm']
    have hcomp : P.orthogonalProjectionOnto.toLinearMap.comp P.subtypeL.toLinearMap =
        LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.trace_id]
  have htr : ∀ (P : Submodule ℝ (Amb n ℓ)) (a : ℝ) (φ : Amb n ℓ →L[ℝ] ℝ) (u : Amb n ℓ),
      LinearMap.trace ℝ (Amb n ℓ) ((a • ContinuousLinearMap.id ℝ (Amb n ℓ) +
          φ.smulRight u).toLinearMap ∘ₗ P.starProjection.toLinearMap) =
        a * Module.finrank ℝ P + φ (P.starProjection u) := by
    intro P a φ u
    have hcomp : (a • ContinuousLinearMap.id ℝ (Amb n ℓ) + φ.smulRight u).toLinearMap ∘ₗ
          P.starProjection.toLinearMap =
        a • P.starProjection.toLinearMap +
          (φ.toLinearMap ∘ₗ P.starProjection.toLinearMap).smulRight u := by
      ext w; simp
    rw [hcomp, map_add, map_smul, LinearMap.trace_smulRight, htrP]
    simp
  have hFTC : ∀ x : Amb n ℓ, (τ ^ n)⁻¹ * g (τ⁻¹ • x) - g x = n * F x + F' x x := by
    intro x
    have hd : ∀ s ∈ uIcc (1 : ℝ) τ⁻¹, HasDerivAt (fun s : ℝ => s ^ n * g (s • x))
        ((n : ℝ) * s ^ (n - 1) * g (s • x) + s ^ n * fderiv ℝ g (s • x) x) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => g (s • x)) (fderiv ℝ g (s • x) x) s := by
        have := (hgd (s • x)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const x)
        rw [one_smul] at this
        exact this
      have h2 := (hasDerivAt_pow n s).mul h1
      convert h2 using 1
    have hint1 : IntervalIntegrable (fun s : ℝ => (n : ℝ) * (s ^ (n - 1) * g (s • x))) volume 1 τ⁻¹ :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hint2 : IntervalIntegrable (fun s : ℝ => s ^ n * fderiv ℝ g (s • x) x) volume 1 τ⁻¹ :=
      Continuous.intervalIntegrable ((continuous_pow n).mul
        ((hg'c.comp (continuous_id.smul continuous_const)).clm_apply continuous_const)) _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      have := hint1.add hint2
      refine this.congr ?_
      intro s _
      simp only
      ring)
    have happ : F' x x = ∫ s in (1 : ℝ)..τ⁻¹, s ^ n * fderiv ℝ g (s • x) x := by
      simp only [hF'def]
      rw [ContinuousLinearMap.intervalIntegral_apply (hF'int x) x]
      simp
    rw [happ, show (n : ℝ) * F x = ∫ s in (1 : ℝ)..τ⁻¹, (n : ℝ) * (s ^ (n - 1) * g (s • x)) by
      simp only [hFdef]; rw [intervalIntegral.integral_const_mul],
      ← intervalIntegral.integral_add hint1 hint2]
    rw [show (fun s : ℝ => (n : ℝ) * (s ^ (n - 1) * g (s • x)) + s ^ n * fderiv ℝ g (s • x) x) =
        fun s : ℝ => (n : ℝ) * s ^ (n - 1) * g (s • x) + s ^ n * fderiv ℝ g (s • x) x by
      funext s; ring, hftc]
    simp [inv_pow]
  have hμβ : V.weight (closedBall 0 β) < ⊤ := by
    exact lt_top_iff_ne_top.2 (V.weight_finite_on_compact _ (isCompact_closedBall 0 β) hβU)
  have happ : Continuous (fun p : (Amb n ℓ →L[ℝ] Amb n ℓ) × Amb n ℓ => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hperp_meas : AEStronglyMeasurable (fun x => x - p x x) V.weight :=
    aestronglyMeasurable_id.sub
      (happ.comp_aestronglyMeasurable (hT1.prodMk aestronglyMeasurable_id))
  set J : Amb n ℓ → ℝ :=
    fun x => ∫ s in (1 : ℝ)..τ⁻¹, s ^ n * fderiv ℝ g (s • x) (x - p x x) with hJdef
  have hJeq : ∀ x, J x = F' x (x - p x x) := by
    intro x
    simp only [hJdef, hF'def]
    rw [ContinuousLinearMap.intervalIntegral_apply (hF'int x)]
    simp
  set L : Amb n ℓ → ℝ := fun x => (τ ^ n)⁻¹ * g (τ⁻¹ • x) - g x with hLdef
  have hLsupp : Function.support L ⊆ closedBall 0 β := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    apply hx
    simp only [hLdef]
    rw [hg0 x h, hg0 (τ⁻¹ • x) (lt_of_lt_of_le h (hsx _ x hτ1'))]
    simp
  have hL_int : Integrable L V.weight := by
    rw [← integrableOn_iff_integrable_of_support_subset hLsupp]
    refine Measure.integrableOn_of_bounded (M := (τ ^ n)⁻¹ * Cg + Cg) hμβ.ne
      (Continuous.aestronglyMeasurable (by simp only [hLdef]; fun_prop))
      (Eventually.of_forall fun x => ?_)
    simp only [hLdef]
    calc ‖(τ ^ n)⁻¹ * g (τ⁻¹ • x) - g x‖ ≤ ‖(τ ^ n)⁻¹ * g (τ⁻¹ • x)‖ + ‖g x‖ := norm_sub_le _ _
      _ ≤ (τ ^ n)⁻¹ * Cg + Cg := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hCg _) (by positivity)) (hCg _)
  have hF'bound : ∀ x, ‖F' x‖ ≤ (τ⁻¹) ^ n * Cg' * |τ⁻¹ - 1| := by
    intro x
    simp only [hF'def]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hτ1'] at hs
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (by linarith [hs.1])]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith [hs.1]) hs.2 n) (hCg' _) (norm_nonneg _)
      (pow_nonneg (by linarith [hτ1']) n)
  have hJsupp : Function.support J ⊆ closedBall 0 β := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    apply hx
    rw [hJeq, hF'0 x h]
    simp
  have hJ_int : Integrable J V.weight := by
    rw [← integrableOn_iff_integrable_of_support_subset hJsupp]
    have hJm : AEStronglyMeasurable J V.weight := by
      have : J = fun x => F' x (x - p x x) := funext hJeq
      rw [this]
      exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hF'cont.aestronglyMeasurable.prodMk hperp_meas)
    refine Measure.integrableOn_of_bounded (M := (τ⁻¹) ^ n * Cg' * |τ⁻¹ - 1| * β) hμβ.ne hJm ?_
    refine (ae_restrict_mem measurableSet_closedBall).mono fun x hx => ?_
    rw [hJeq]
    calc ‖F' x (x - p x x)‖ ≤ ‖F' x‖ * ‖x - p x x‖ := (F' x).le_opNorm _
      _ ≤ (τ⁻¹) ^ n * Cg' * |τ⁻¹ - 1| * β := by
        apply mul_le_mul (hF'bound x) _ (norm_nonneg _) (le_trans (norm_nonneg _) (hF'bound x))
        rw [mem_closedBall, dist_zero_right] at hx
        exact (hPx x).trans hx
  have hdiv : ∀ᵐ x ∂V.weight, LinearMap.trace ℝ (Amb n ℓ) ((fderiv ℝ X x).toLinearMap.comp (p x).toLinearMap) = L x - J x := by
    filter_upwards [hT2] with x hx
    obtain ⟨Q, hQn, hQx⟩ := hx
    rw [(hXderiv x).fderiv, hQx, htr, hQn, hJeq, hQx]
    have := hFTC x
    simp only [hLdef]
    rw [this, map_sub]
    ring
  have hXH : ∀ x, inner ℝ (X x) (H x) = F x * inner ℝ x (H x) := by
    intro x
    simp only [hXdef]
    exact real_inner_smul_left _ _ _
  have hint_div : ∫ x, LinearMap.trace ℝ (Amb n ℓ) ((fderiv ℝ X x).toLinearMap.comp (p x).toLinearMap) ∂V.weight = ∫ x, L x ∂V.weight - ∫ x, J x ∂V.weight := by
    rw [integral_congr_ae hdiv, integral_sub hL_int hJ_int]
  have key' := key
  simp only [hXH] at key'
  linarith

private theorem conicalLayerCake : ∀ {n ℓ : ℕ} (ν : Measure (Amb n ℓ)) (w : Amb n ℓ → ℝ) (m : ℕ) (a R K : ℝ) (_ha : 0 < a) (_haR : a ≤ R) (_hνR : ν (closedBall 0 R) < ⊤) (_hw0 : ∀ x, 0 ≤ w x) (_hw : IntegrableOn w (closedBall 0 R) ν) (_hK : ∀ t ∈ Icc a R, ∫ x in closedBall (0 : Amb n ℓ) t, w x ∂ν ≤ K * t ^ m),
    ∫ x in closedBall (0 : Amb n ℓ) R \ closedBall 0 a, (‖x‖ ^ m)⁻¹ * w x ∂ν ≤
          K * (1 + m * Real.log (R / a)) := by
  intro n ℓ ν w m a R K ha haR hνR hw0 hw hK
  set A := closedBall (0 : Amb n ℓ) R \ closedBall 0 a with hA
  have hR : 0 < R := lt_of_lt_of_le ha haR
  have hAm : MeasurableSet A := measurableSet_closedBall.diff measurableSet_closedBall
  have hAR : A ⊆ closedBall 0 R := sdiff_subset
  have hwA : IntegrableOn w A ν := hw.mono_set hAR
  have hK0 : 0 ≤ K := by
    have h1 := hK a ⟨le_rfl, haR⟩
    have h2 : 0 ≤ ∫ x in closedBall (0 : Amb n ℓ) a, w x ∂ν := setIntegral_nonneg
      measurableSet_closedBall fun x _ => hw0 x
    have h3 : 0 < a ^ m := pow_pos ha m
    by_contra hneg
    push Not at hneg
    have : K * a ^ m < 0 := mul_neg_of_neg_of_pos hneg h3
    linarith
  set f : Amb n ℓ → ℝ → ℝ := fun x t => if ‖x‖ < t then (m : ℝ) * (t ^ (m + 1))⁻¹ else 0
    with hfdef
  have hpt : ∀ x ∈ A, (‖x‖ ^ m)⁻¹ = (R ^ m)⁻¹ + ∫ t in Ioc a R, f x t := by
    intro x hx
    rw [hA, Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_closedBall, dist_zero_right,
      not_le] at hx
    have hx0 : 0 < ‖x‖ := lt_trans ha hx.2
    have hset : ∫ t in Ioc a R, f x t = ∫ t in Ioc ‖x‖ R, (m : ℝ) * (t ^ (m + 1))⁻¹ := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1
      funext t
      simp only [indicator, mem_Ioc, hfdef]
      by_cases h1 : ‖x‖ < t
      · by_cases h2 : t ≤ R
        · simp [h1, h2, lt_trans hx.2 h1]
        · simp [h2]
      · simp [h1]
    rw [hset, ← intervalIntegral.integral_of_le hx.1]
    have hd : ∀ t ∈ uIcc ‖x‖ R, HasDerivAt (fun t : ℝ => -(t ^ m)⁻¹) ((m : ℝ) * (t ^ (m + 1))⁻¹) t := by
      intro t ht
      rw [uIcc_of_le hx.1] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hx0 ht.1).ne'
      have h := ((hasDerivAt_pow m t).inv (pow_ne_zero m ht0)).neg
      convert h using 1
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · rw [neg_div, neg_neg, ← pow_mul, show m * 2 = (m - 1) + (m + 1) by omega, pow_add]
        have h1 : t ^ (m - 1) ≠ 0 := pow_ne_zero _ ht0
        have h2 : t ^ (m + 1) ≠ 0 := pow_ne_zero _ ht0
        field_simp
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · ring
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ (continuousOn_pow _)
      intro t ht
      rw [uIcc_of_le hx.1] at ht
      exact pow_ne_zero _ (lt_of_lt_of_le hx0 ht.1).ne'
  have hc0 : 0 ≤ (m : ℝ) * (a ^ (m + 1))⁻¹ :=
    mul_nonneg (Nat.cast_nonneg m) (inv_nonneg.2 (pow_nonneg ha.le _))
  have hνA : IsFiniteMeasure (ν.restrict A) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact (measure_mono hAR).trans_lt hνR⟩
  have hfb : ∀ x t, t ∈ Ioc a R → 0 ≤ f x t ∧ f x t ≤ (m : ℝ) * (a ^ (m + 1))⁻¹ := by
    intro x t ht
    simp only [hfdef]
    split_ifs
    · refine ⟨mul_nonneg (Nat.cast_nonneg m) (inv_nonneg.2 (pow_nonneg (lt_trans ha ht.1).le _)), ?_⟩
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
      exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le ht.1.le _)
    · exact ⟨le_rfl, hc0⟩
  have hfm : Measurable (Function.uncurry f) := by
    simp only [hfdef, Function.uncurry_def]
    refine Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd)
      ?_ measurable_const
    exact measurable_const.mul ((measurable_snd.pow_const _).inv)
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a R)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hprod : Integrable (Function.uncurry fun x t => f x t * w x)
      ((ν.restrict A).prod (volume.restrict (Ioc a R))) := by
    have hG : Integrable (fun z : Amb n ℓ × ℝ => ((m : ℝ) * (a ^ (m + 1))⁻¹ * w z.1) * (1 : ℝ))
        ((ν.restrict A).prod (volume.restrict (Ioc a R))) :=
      (hwA.const_mul _).mul_prod (integrable_const (1 : ℝ))
    refine hG.mono' ?_ ?_
    · exact hfm.aestronglyMeasurable.mul hwA.aestronglyMeasurable.comp_fst
    · have hmem : ∀ᵐ z ∂((ν.restrict A).prod (volume.restrict (Ioc a R))), z.2 ∈ Ioc a R := by
        rw [Measure.ae_prod_iff_ae_ae]
        · exact Eventually.of_forall fun x => ae_restrict_mem measurableSet_Ioc
        · exact measurable_snd measurableSet_Ioc
      filter_upwards [hmem] with z hz
      rw [show Function.uncurry (fun x t => f x t * w x) z = f z.1 z.2 * w z.1 from rfl, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfb z.1 z.2 hz).1 (hw0 z.1))]
      exact mul_le_mul_of_nonneg_right (hfb z.1 z.2 hz).2 (hw0 z.1)
  have hint1 : IntegrableOn (fun x => (∫ t in Ioc a R, f x t) * w x) A ν := by
    refine Integrable.mono' (hwA.const_mul ((m : ℝ) * (a ^ (m + 1))⁻¹ * (R - a))) ?_ ?_
    · exact (hprod.integral_prod_left.congr (Eventually.of_forall fun x => by
        simp only [Function.uncurry_apply_pair]
        exact integral_mul_const _ _)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (hw0 x)]
      apply mul_le_mul_of_nonneg_right _ (hw0 x)
      calc ‖∫ t in Ioc a R, f x t‖ ≤ (m : ℝ) * (a ^ (m + 1))⁻¹ * volume.real (Ioc a R) := by
            apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
            intro t ht
            rw [Real.norm_of_nonneg (hfb x t ht).1]
            exact (hfb x t ht).2
        _ = (m : ℝ) * (a ^ (m + 1))⁻¹ * (R - a) := by
            rw [Real.volume_real_Ioc_of_le haR]
  have hsplit : ∫ x in A, (‖x‖ ^ m)⁻¹ * w x ∂ν =
      (R ^ m)⁻¹ * ∫ x in A, w x ∂ν + ∫ x in A, (∫ t in Ioc a R, f x t) * w x ∂ν := by
    rw [← integral_const_mul, ← integral_add (hwA.const_mul _) hint1]
    apply setIntegral_congr_fun hAm
    intro x hx
    simp only
    rw [hpt x hx]
    ring
  have hfub : ∫ x in A, (∫ t in Ioc a R, f x t) * w x ∂ν =
      ∫ t in Ioc a R, (∫ x in A, f x t * w x ∂ν) := by
    have : ∀ x, (∫ t in Ioc a R, f x t) * w x = ∫ t in Ioc a R, f x t * w x :=
      fun x => (integral_mul_const _ _).symm
    simp_rw [this]
    exact integral_integral_swap hprod
  have hinner : ∀ t ∈ Ioc a R, ∫ x in A, f x t * w x ∂ν ≤ (m : ℝ) * K * t⁻¹ := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    have hBt : closedBall (0 : Amb n ℓ) t ⊆ closedBall 0 R := closedBall_subset_closedBall ht.2
    calc ∫ x in A, f x t * w x ∂ν
        ≤ ∫ x in closedBall (0 : Amb n ℓ) t, (m : ℝ) * (t ^ (m + 1))⁻¹ * w x ∂ν := by
          rw [← integral_indicator hAm, ← integral_indicator measurableSet_closedBall]
          apply integral_mono_of_nonneg
          · refine Eventually.of_forall fun x => ?_
            simp only [indicator]
            split_ifs
            · exact mul_nonneg (hfb x t ht).1 (hw0 x)
            · exact le_rfl
          · rw [integrable_indicator_iff measurableSet_closedBall]
            exact (hw.mono_set hBt).const_mul _
          · refine Eventually.of_forall fun x => ?_
            simp only [indicator, hfdef]
            by_cases hxA : x ∈ A
            · by_cases hxt : ‖x‖ < t
              · have : x ∈ closedBall (0 : Amb n ℓ) t := by
                  rw [mem_closedBall, dist_zero_right]; exact hxt.le
                simp [hxA, hxt, this]
              · simp only [hxA, hxt, ite_true, ite_false, zero_mul]
                split_ifs
                · exact mul_nonneg (by positivity) (hw0 x)
                · exact le_rfl
            · simp only [hxA, ite_false]
              split_ifs
              · exact mul_nonneg (by positivity) (hw0 x)
              · exact le_rfl
      _ = (m : ℝ) * (t ^ (m + 1))⁻¹ * ∫ x in closedBall (0 : Amb n ℓ) t, w x ∂ν :=
          integral_const_mul _ _
      _ ≤ (m : ℝ) * (t ^ (m + 1))⁻¹ * (K * t ^ m) :=
          mul_le_mul_of_nonneg_left (hK t ⟨ht.1.le, ht.2⟩) (by positivity)
      _ = (m : ℝ) * K * t⁻¹ := by
          rw [pow_succ]
          field_simp
  have hwAR : ∫ x in A, w x ∂ν ≤ K * R ^ m :=
    (setIntegral_mono_set hw (Eventually.of_forall fun x => hw0 x)
      (Eventually.of_forall hAR)).trans (hK R ⟨haR, le_rfl⟩)
  calc ∫ x in A, (‖x‖ ^ m)⁻¹ * w x ∂ν
      = (R ^ m)⁻¹ * ∫ x in A, w x ∂ν + ∫ t in Ioc a R, (∫ x in A, f x t * w x ∂ν) := by
        rw [hsplit, hfub]
    _ ≤ (R ^ m)⁻¹ * (K * R ^ m) + ∫ t in Ioc a R, (m : ℝ) * K * t⁻¹ := by
        apply add_le_add (mul_le_mul_of_nonneg_left hwAR (by positivity))
        apply integral_mono_of_nonneg
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
          exact integral_nonneg fun x => mul_nonneg (hfb x t ht).1 (hw0 x)
        · apply ContinuousOn.integrableOn_Icc (continuousOn_const.mul (continuousOn_inv₀.mono
            fun t ht => (lt_of_lt_of_le ha ht.1).ne')) |>.mono_set Ioc_subset_Icc_self
        · exact (ae_restrict_mem measurableSet_Ioc).mono hinner
    _ = K * (1 + m * Real.log (R / a)) := by
        rw [← intervalIntegral.integral_of_le haR, intervalIntegral.integral_const_mul,
          integral_inv_of_pos ha hR]
        field_simp

private theorem conicalFTC : ∀ {n ℓ : ℕ} (_hn : 1 ≤ n) (g : Amb n ℓ → ℝ) (_hg : ContDiff ℝ 1 g) (τ : ℝ) (_hτ : 0 < τ) (_hτ1 : τ ≤ 1) (x : Amb n ℓ),
    (τ ^ n)⁻¹ * g (τ⁻¹ • x) - g x = n * (∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x)) +
          ∫ s in (1 : ℝ)..τ⁻¹, s ^ n * fderiv ℝ g (s • x) x := by
  intro n ℓ hn g hg τ hτ hτ1 x
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hd : ∀ s ∈ uIcc (1 : ℝ) τ⁻¹, HasDerivAt (fun s : ℝ => s ^ n * g (s • x))
      ((n : ℝ) * s ^ (n - 1) * g (s • x) + s ^ n * fderiv ℝ g (s • x) x) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => g (s • x)) (fderiv ℝ g (s • x) x) s := by
      have := (hgd (s • x)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const x)
      rw [one_smul] at this
      exact this
    have h2 := (hasDerivAt_pow n s).mul h1
    convert h2 using 1
  have hint1 : IntervalIntegrable (fun s : ℝ => (n : ℝ) * (s ^ (n - 1) * g (s • x))) volume 1 τ⁻¹ :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint2 : IntervalIntegrable (fun s : ℝ => s ^ n * fderiv ℝ g (s • x) x) volume 1 τ⁻¹ :=
    Continuous.intervalIntegrable ((continuous_pow n).mul
      ((hg'c.comp (continuous_id.smul continuous_const)).clm_apply continuous_const)) _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    have := hint1.add hint2
    refine this.congr ?_
    intro s _
    simp only
    ring)
  rw [show (n : ℝ) * (∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x)) =
      ∫ s in (1 : ℝ)..τ⁻¹, (n : ℝ) * (s ^ (n - 1) * g (s • x)) by
    rw [intervalIntegral.integral_const_mul], ← intervalIntegral.integral_add hint1 hint2]
  rw [show (fun s : ℝ => (n : ℝ) * (s ^ (n - 1) * g (s • x)) + s ^ n * fderiv ℝ g (s • x) x) =
      fun s : ℝ => (n : ℝ) * s ^ (n - 1) * g (s • x) + s ^ n * fderiv ℝ g (s • x) x by
    funext s; ring, hftc]
  simp [inv_pow]

private theorem conicalMonotonicityIdentity : ∀ {n ℓ : ℕ} (_hn : 1 ≤ n) {U : Set (Amb n ℓ)} (_hU : IsOpen U) (V : Varifold n U) (p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ)) (H : Amb n ℓ → Amb n ℓ) (_hLoc : LocallyIntegrableOn H U V.weight) (_hdiv : HasTangentDivergence V p H) (_hT1 : AEStronglyMeasurable p V.weight) (_hT2 : ∀ᵐ x ∂V.weight, ∃ P : Submodule ℝ (Amb n ℓ), Module.finrank ℝ P = n ∧ p x = P.starProjection) (_hPx : ∀ x, ‖x - p x x‖ ≤ ‖x‖) (_hPi : ∀ x, inner ℝ x (x - p x x) = ‖x - p x x‖ ^ 2) (_hB1 : closedBall (0 : Amb n ℓ) 1 ⊆ U) (σ δ : ℝ) (_hσ : 0 < σ) (_hσ1 : σ ≤ 1) (_hHδ : ∀ t ∈ Icc σ 1, ∫ x in closedBall (0 : Amb n ℓ) t, ‖H x‖ ∂V.weight ≤ δ * t ^ (n - 1)),
    |((V.weight (closedBall 0 1)).toReal - (V.weight (closedBall 0 σ)).toReal / σ ^ n) -
          ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ,
            ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ∂V.weight| ≤
          δ * (2 + Real.log σ⁻¹) := by
  intro n ℓ hn U hU V p H hLoc hdiv hT1 hT2 hPx hPi hB1 σ δ hσ hσ1 hHδ
  have hσ1' : (1 : ℝ) ≤ σ⁻¹ := one_le_inv_iff₀.2 ⟨hσ, hσ1⟩
  have hn0 : n ≠ 0 := by omega
  obtain ⟨ε, hε, hεU⟩ :=
    (isCompact_closedBall (0 : Amb n ℓ) 1).exists_cthickening_subset_open hU hB1
  rw [cthickening_closedBall hε.le zero_le_one] at hεU
  set R' : ℝ := ε + 1 with hR'
  have hR'1 : 1 < R' := by linarith
  have hμR' : V.weight (closedBall 0 R') < ⊤ := by
    exact lt_top_iff_ne_top.2 (V.weight_finite_on_compact _ (isCompact_closedBall 0 R') hεU)
  have hμ1 : V.weight (closedBall 0 1) < ⊤ :=
    (measure_mono (closedBall_subset_closedBall hR'1.le)).trans_lt hμR'
  have hHint : IntegrableOn H (closedBall 0 R') V.weight :=
    hLoc.integrableOn_compact_subset hεU (isCompact_closedBall 0 R')
  obtain ⟨η, hηdef⟩ : ∃ η : ℕ → ℝ, η = fun k : ℕ => ε / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hη : ∀ k, 0 < η k := fun k => by rw [hηdef]; exact div_pos hε (by positivity)
  have hηε : ∀ k, η k ≤ ε := fun k => by
    rw [hηdef]; exact div_le_self hε.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℕ → ℝ → ℝ, γ = fun k u => 1 - Real.smoothTransition ((u - 1) / η k) :=
    ⟨_, rfl⟩
  have hγ1 : ∀ k u, u ≤ 1 → γ k u = 1 := by
    intro k u hu
    simp only [hγdef]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (hη k).le)]
    ring
  have hγ0 : ∀ k u, 1 + η k ≤ u → γ k u = 0 := by
    intro k u hu
    simp only [hγdef]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (hη k)).2 (by linarith))]
    ring
  have hγb : ∀ k u, 0 ≤ γ k u ∧ γ k u ≤ 1 := by
    intro k u
    simp only [hγdef]
    constructor <;> linarith [Real.smoothTransition.le_one ((u - 1) / η k),
      Real.smoothTransition.nonneg ((u - 1) / η k)]
  obtain ⟨γi, hγidef⟩ : ∃ γi : ℝ → ℝ, γi = fun u => if u ≤ 1 then 1 else 0 := ⟨_, rfl⟩
  have hγlim : ∀ u, Tendsto (fun k => γ k u) atTop (𝓝 (γi u)) := by
    intro u
    by_cases hu : u ≤ 1
    · simp only [hγidef, hu, ite_true]
      exact tendsto_const_nhds.congr (fun k => (hγ1 k u hu).symm)
    · push Not at hu
      simp only [hγidef, not_le.2 hu, ite_false]
      apply tendsto_const_nhds.congr'
      have hev : ∀ᶠ k : ℕ in atTop, η k ≤ u - 1 := by
        obtain ⟨N, hN⟩ := exists_nat_gt (ε / (u - 1))
        filter_upwards [eventually_ge_atTop N] with k hk
        simp only [hηdef]
        have hk' : (N : ℝ) ≤ k := Nat.cast_le.2 hk
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by linarith)] at hN
        nlinarith
      filter_upwards [hev] with k hk
      exact (hγ0 k u (by linarith)).symm
  have hγcd : ∀ k, ContDiff ℝ 1 (γ k) := by
    intro k
    simp only [hγdef]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → Amb n ℓ → ℝ, g = fun k y => γ k ‖y‖ := ⟨_, rfl⟩
  have hgcd : ∀ k, ContDiff ℝ 1 (g k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds y one_pos] with z hz
      rw [hy, mem_ball, dist_zero_right] at hz
      simp only [hgdef]
      exact hγ1 k _ hz.le
    · rw [hgdef]
      exact (hγcd k).contDiffAt.comp y (contDiffAt_norm ℝ hy)
  have hgb : ∀ k y, 0 ≤ g k y ∧ g k y ≤ 1 := fun k y => by rw [hgdef]; exact hγb k ‖y‖
  have hglim : ∀ y, Tendsto (fun k => g k y) atTop (𝓝 (γi ‖y‖)) := fun y => by
    simp only [hgdef]; exact hγlim ‖y‖
  have hg0 : ∀ k (y : Amb n ℓ), R' < ‖y‖ → g k y = 0 := by
    intro k y hy
    simp only [hgdef]
    exact hγ0 k _ (by linarith [hηε k])
  have hgsupp : ∀ k, tsupport (g k) ⊆ closedBall 0 R' := by
    intro k
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    exact hy (hg0 k y h)
  have hnormd : ∀ y : Amb n ℓ, y ≠ 0 →
      HasFDerivAt (fun z : Amb n ℓ => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    intro y hy
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h := (Real.hasDerivAt_sqrt (pow_pos hr 2).ne').comp_hasFDerivAt y
      (hasFDerivAt_id y).norm_sq
    convert h using 1
    · funext z; simp [Real.sqrt_sq (norm_nonneg _)]
    · ext v; simp [Real.sqrt_sq hr.le]; field_simp
  have hgderiv : ∀ k (y : Amb n ℓ), y ≠ 0 → ∀ v,
      fderiv ℝ (g k) y v = deriv (γ k) ‖y‖ * (‖y‖⁻¹ * inner ℝ y v) := by
    intro k y hy v
    have h1 : HasDerivAt (γ k) (deriv (γ k) ‖y‖) ‖y‖ :=
      ((hγcd k).differentiable one_ne_zero _).hasDerivAt
    have h2 := h1.comp_hasFDerivAt y (hnormd y hy)
    rw [show g k = γ k ∘ (fun z => ‖z‖) by rw [hgdef]; rfl, h2.fderiv]
    simp [smul_eq_mul]
  obtain ⟨q, hqdef⟩ : ∃ q : Amb n ℓ → ℝ, q = fun x => ‖x - p x x‖ ^ 2 / ‖x‖ ^ 2 :=
    ⟨_, rfl⟩
  set L : ℕ → Amb n ℓ → ℝ := fun k x => (σ ^ n)⁻¹ * g k (σ⁻¹ • x) - g k x with hLdef
  set F : ℕ → Amb n ℓ → ℝ := fun k x => ∫ s in (1 : ℝ)..σ⁻¹, s ^ (n - 1) * g k (s • x)
    with hFdef
  have hJ : ∀ k x,
      (∫ s in (1 : ℝ)..σ⁻¹, s ^ n * fderiv ℝ (g k) (s • x) (x - p x x)) =
        q x * (L k x - n * F k x) := by
    intro k x
    have hftc := conicalFTC hn (g k) (hgcd k) σ hσ hσ1 x
    simp only [hLdef, hFdef]
    rw [hftc, add_sub_cancel_left]
    by_cases hx : x = 0
    · subst hx
      simp [hqdef]
    · rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hσ1'] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hsx : s • x ≠ 0 := smul_ne_zero hs0.ne' hx
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      simp only
      rw [hgderiv k _ hsx, hgderiv k _ hsx, norm_smul, Real.norm_of_nonneg hs0.le,
        real_inner_smul_left, real_inner_smul_left, hPi x, real_inner_self_eq_norm_sq]
      simp only [hqdef]
      field_simp
  have hid : ∀ k, ∫ x, L k x ∂V.weight =
      ∫ x, q x * (L k x - n * F k x) ∂V.weight - ∫ x, F k x * inner ℝ x (H x) ∂V.weight := by
    intro k
    have h := conicalFirstVariation hn V p H hLoc hdiv hT1 hT2 hPx (g k) R' σ (hgcd k) (hgsupp k) hεU hσ hσ1
    simp only [hJ] at h
    exact h
  set Li : Amb n ℓ → ℝ := fun x => (σ ^ n)⁻¹ * γi ‖σ⁻¹ • x‖ - γi ‖x‖ with hLidef
  set Fi : Amb n ℓ → ℝ := fun x => ∫ s in (1 : ℝ)..σ⁻¹, s ^ (n - 1) * γi ‖s • x‖ with hFidef
  have hgc : ∀ k, Continuous (g k) := fun k => (hgcd k).continuous
  have hpb : ∀ k (x : Amb n ℓ) (s : ℝ), s ∈ uIoc (1 : ℝ) σ⁻¹ →
      ‖s ^ (n - 1) * g k (s • x)‖ ≤ (σ⁻¹) ^ (n - 1) := by
    intro k x s hs
    rw [uIoc_of_le hσ1'] at hs
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (by linarith [hs.1]) _),
      Real.norm_of_nonneg (hgb k _).1]
    calc s ^ (n - 1) * g k (s • x) ≤ (σ⁻¹) ^ (n - 1) * 1 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith [hs.1]) hs.2 _) (hgb k _).2 (hgb k _).1
            (by positivity)
      _ = _ := mul_one _
  have hLlim : ∀ x, Tendsto (fun k => L k x) atTop (𝓝 (Li x)) := fun x =>
    ((hglim _).const_mul _).sub (hglim _)
  have hFlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (Fi x)) := by
    intro x
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (σ⁻¹) ^ (n - 1))
    · exact Eventually.of_forall fun k => (Continuous.aestronglyMeasurable
        ((continuous_pow _).mul ((hgc k).comp (continuous_id.smul continuous_const))))
    · exact Eventually.of_forall fun k => Eventually.of_forall fun s hs => hpb k x s hs
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s _ => (hglim _).const_mul _
  set CF : ℝ := (σ⁻¹) ^ (n - 1) * (σ⁻¹ - 1) with hCF
  have hLb : ∀ k x, |L k x| ≤ (σ ^ n)⁻¹ + 1 := by
    intro k x
    simp only [hLdef]
    have h1 := hgb k (σ⁻¹ • x)
    have h2 := hgb k x
    have hσn : 0 < (σ ^ n)⁻¹ := by positivity
    calc |(σ ^ n)⁻¹ * g k (σ⁻¹ • x) - g k x| ≤ |(σ ^ n)⁻¹ * g k (σ⁻¹ • x)| + |g k x| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le ((σ ^ n)⁻¹ * g k (σ⁻¹ • x)) (g k x)
      _ ≤ (σ ^ n)⁻¹ + 1 := by
          rw [abs_mul, abs_of_pos hσn, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
          exact add_le_add (mul_le_of_le_one_right hσn.le h1.2) h2.2
  have hFb : ∀ k x, |F k x| ≤ CF := by
    intro k x
    simp only [hFdef]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := σ⁻¹)
      (C := (σ⁻¹) ^ (n - 1)) (f := fun s => s ^ (n - 1) * g k (s • x))
      (fun s hs => hpb k x s hs)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ⁻¹ - 1)] at this
    exact this
  have hsx : ∀ (s : ℝ) (x : Amb n ℓ), 1 ≤ s → ‖x‖ ≤ ‖s • x‖ := by
    intro s x hs
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ s * ‖x‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg x)
  have hL0 : ∀ k x, R' < ‖x‖ → L k x = 0 := by
    intro k x hx
    simp only [hLdef]
    rw [hg0 k x hx, hg0 k _ (lt_of_lt_of_le hx (hsx _ x hσ1'))]
    ring
  have hF0 : ∀ k x, R' < ‖x‖ → F k x = 0 := by
    intro k x hx
    simp only [hFdef]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s hs
    rw [uIcc_of_le hσ1'] at hs
    simp only
    rw [hg0 k _ (lt_of_lt_of_le hx (hsx s x hs.1)), mul_zero]
  have hq1 : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := by
    intro x
    simp only [hqdef]
    refine ⟨by positivity, ?_⟩
    rcases eq_or_ne x 0 with hx | hx
    · subst hx; simp
    · rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hPx x) 2
  have happ : Continuous (fun p : (Amb n ℓ →L[ℝ] Amb n ℓ) × Amb n ℓ => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hperp_meas : AEStronglyMeasurable (fun x => x - p x x) V.weight :=
    aestronglyMeasurable_id.sub
      (happ.comp_aestronglyMeasurable (hT1.prodMk aestronglyMeasurable_id))
  have hq_meas : AEStronglyMeasurable q V.weight := by
    simp only [hqdef]
    exact ((hperp_meas.aemeasurable.norm.pow_const 2).div
      (measurable_norm.pow_const 2).aemeasurable).aestronglyMeasurable
  have hLc : ∀ k, Continuous (L k) := fun k => by
    have hgck := hgc k
    simp only [hLdef]
    fun_prop
  have hFc : ∀ k, Continuous (F k) := fun k => by
    simp only [hFdef]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x s => s ^ (n - 1) * g k (s • x))
    exact ((continuous_pow _).comp continuous_snd).mul
      ((hgc k).comp (continuous_snd.smul continuous_fst))
  have hind : ∀ c : ℝ, Integrable ((closedBall (0 : Amb n ℓ) R').indicator (fun _ => c))
      V.weight := by
    intro c
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const hμR'.ne
  have hlim1 : Tendsto (fun k => ∫ x, L k x ∂V.weight) atTop (𝓝 (∫ x, Li x ∂V.weight)) := by
    apply tendsto_integral_of_dominated_convergence
      ((closedBall (0 : Amb n ℓ) R').indicator (fun _ => (σ ^ n)⁻¹ + 1))
    · exact fun k => (hLc k).aestronglyMeasurable
    · exact hind _
    · intro k
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ closedBall (0 : Amb n ℓ) R'
      · rw [indicator_of_mem hx, Real.norm_eq_abs]
        exact hLb k x
      · rw [indicator_of_notMem hx]
        rw [mem_closedBall, dist_zero_right, not_le] at hx
        rw [hL0 k x hx, norm_zero]
    · exact Eventually.of_forall hLlim
  have hlim2 : Tendsto (fun k => ∫ x, q x * (L k x - n * F k x) ∂V.weight) atTop
      (𝓝 (∫ x, q x * (Li x - n * Fi x) ∂V.weight)) := by
    apply tendsto_integral_of_dominated_convergence
      ((closedBall (0 : Amb n ℓ) R').indicator (fun _ => (σ ^ n)⁻¹ + 1 + n * CF))
    · exact fun k => hq_meas.mul ((hLc k).sub (continuous_const.mul (hFc k))).aestronglyMeasurable
    · exact hind _
    · intro k
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ closedBall (0 : Amb n ℓ) R'
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        have h1 := hq1 x
        have h2 : |L k x - n * F k x| ≤ (σ ^ n)⁻¹ + 1 + n * CF := by
          calc |L k x - n * F k x| ≤ |L k x| + |n * F k x| := by
                simpa only [Real.norm_eq_abs] using norm_sub_le (L k x) (n * F k x)
            _ ≤ (σ ^ n)⁻¹ + 1 + n * CF := by
              rw [abs_mul (n : ℝ) (F k x), Nat.abs_cast]
              exact add_le_add (hLb k x) (mul_le_mul_of_nonneg_left (hFb k x) (Nat.cast_nonneg n))
        rw [abs_of_nonneg h1.1]
        calc q x * |L k x - n * F k x| ≤ 1 * ((σ ^ n)⁻¹ + 1 + n * CF) :=
              mul_le_mul h1.2 h2 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      · rw [indicator_of_notMem hx]
        rw [mem_closedBall, dist_zero_right, not_le] at hx
        rw [hL0 k x hx, hF0 k x hx]
        simp
    · exact Eventually.of_forall fun x => ((hLlim x).sub ((hFlim x).const_mul _)).const_mul _
  have hlim3 : Tendsto (fun k => ∫ x, F k x * inner ℝ x (H x) ∂V.weight) atTop
      (𝓝 (∫ x, Fi x * inner ℝ x (H x) ∂V.weight)) := by
    apply tendsto_integral_of_dominated_convergence
      ((closedBall (0 : Amb n ℓ) R').indicator (fun x => CF * (R' * ‖H x‖)))
    · intro k
      have heq : (fun x => F k x * inner ℝ x (H x)) =
          (closedBall (0 : Amb n ℓ) R').indicator (fun x => F k x * inner ℝ x (H x)) := by
        funext x
        by_cases hx : x ∈ closedBall (0 : Amb n ℓ) R'
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          rw [mem_closedBall, dist_zero_right, not_le] at hx
          rw [hF0 k x hx, zero_mul]
      rw [heq, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
      exact (hFc k).aestronglyMeasurable.mul (continuous_inner.comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk hHint.aestronglyMeasurable))
    · rw [integrable_indicator_iff measurableSet_closedBall]
      exact (hHint.norm.const_mul R').const_mul CF
    · intro k
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ closedBall (0 : Amb n ℓ) R'
      · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs]
        have hxR : ‖x‖ ≤ R' := by rwa [mem_closedBall, dist_zero_right] at hx
        apply mul_le_mul (hFb k x) _ (norm_nonneg _) (le_trans (abs_nonneg _) (hFb k x))
        calc ‖inner ℝ x (H x)‖ ≤ ‖x‖ * ‖H x‖ := norm_inner_le_norm _ _
          _ ≤ R' * ‖H x‖ := mul_le_mul_of_nonneg_right hxR (norm_nonneg _)
      · rw [indicator_of_notMem hx]
        rw [mem_closedBall, dist_zero_right, not_le] at hx
        rw [hF0 k x hx]
        simp
    · exact Eventually.of_forall fun x => (hFlim x).mul_const _
  have hlimid : ∫ x, Li x ∂V.weight = ∫ x, q x * (Li x - n * Fi x) ∂V.weight -
      ∫ x, Fi x * inner ℝ x (H x) ∂V.weight := by
    have h' : Tendsto (fun k => ∫ x, L k x ∂V.weight) atTop
        (𝓝 (∫ x, q x * (Li x - n * Fi x) ∂V.weight - ∫ x, Fi x * inner ℝ x (H x) ∂V.weight)) :=
      (hlim2.sub hlim3).congr (fun k => (hid k).symm)
    exact tendsto_nhds_unique hlim1 h'
  have hnorm : ∀ (s : ℝ) (x : Amb n ℓ), 0 ≤ s → ‖s • x‖ = s * ‖x‖ := fun s x hs => by
    rw [norm_smul, Real.norm_of_nonneg hs]
  have hFi_c : ∀ (x : Amb n ℓ) (c : ℝ), 1 ≤ c → c ≤ σ⁻¹ →
      (∀ s, 1 < s → s ≤ c → s * ‖x‖ ≤ 1) → (∀ s, c < s → s ≤ σ⁻¹ → 1 < s * ‖x‖) →
      Fi x = (c ^ n - 1) / n := by
    intro x c hc1 hcσ h1 h2
    simp only [hFidef]
    rw [intervalIntegral.integral_of_le hσ1']
    have hcongr : ∫ s in Ioc (1 : ℝ) σ⁻¹, s ^ (n - 1) * γi ‖s • x‖ =
        ∫ s in Ioc (1 : ℝ) σ⁻¹, (Ioc (1 : ℝ) c).indicator (fun s => s ^ (n - 1)) s := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp only [hγidef]
      by_cases hsc : s ≤ c
      · rw [indicator_of_mem (show s ∈ Ioc (1 : ℝ) c from ⟨hs.1, hsc⟩), hnorm s x (by linarith [hs.1]),
          ite_eq_left (h1 s hs.1 hsc), mul_one]
      · rw [indicator_of_notMem (fun h => hsc h.2), hnorm s x (by linarith [hs.1]),
          ite_eq_right (not_le.2 (h2 s (not_le.1 hsc) hs.2)), mul_zero]
    rw [hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_right hcσ), ← intervalIntegral.integral_of_le hc1,
      integral_pow, Nat.sub_add_cancel hn, one_pow, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  have hFi_formula : ∀ x : Amb n ℓ, Fi x = if ‖x‖ ≤ σ then ((σ⁻¹) ^ n - 1) / n
      else if ‖x‖ ≤ 1 then ((‖x‖⁻¹) ^ n - 1) / n else 0 := by
    intro x
    split_ifs with hxσ hx1
    · exact hFi_c x σ⁻¹ hσ1' le_rfl
        (fun s _ hs => by
          calc s * ‖x‖ ≤ σ⁻¹ * σ := mul_le_mul hs hxσ (norm_nonneg _) (by positivity)
            _ = 1 := inv_mul_cancel₀ hσ.ne')
        (fun s hs1 hs2 => absurd hs2 (not_le.2 hs1))
    · push Not at hxσ
      have hx0 : 0 < ‖x‖ := lt_trans hσ hxσ
      exact hFi_c x ‖x‖⁻¹ (one_le_inv_iff₀.2 ⟨hx0, hx1⟩) (inv_anti₀ hσ hxσ.le)
        (fun s _ hs => by
          calc s * ‖x‖ ≤ ‖x‖⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
            _ = 1 := inv_mul_cancel₀ hx0.ne')
        (fun s hs1 _ => by
          calc (1 : ℝ) = ‖x‖⁻¹ * ‖x‖ := (inv_mul_cancel₀ hx0.ne').symm
            _ < s * ‖x‖ := mul_lt_mul_of_pos_right hs1 hx0)
    · push Not at hxσ hx1
      have h := hFi_c x 1 le_rfl hσ1' (fun s hs1 hs2 => absurd hs2 (not_le.2 hs1))
        (fun s hs1 _ => by
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ < s * ‖x‖ := mul_lt_mul'' hs1 hx1 zero_le_one zero_le_one)
      rw [h, one_pow, sub_self, zero_div]
  have hLi_formula : ∀ x : Amb n ℓ, Li x =
      (σ ^ n)⁻¹ * (if ‖x‖ ≤ σ then 1 else 0) - (if ‖x‖ ≤ 1 then 1 else 0) := by
    intro x
    simp only [hLidef, hγidef, hnorm _ x (inv_nonneg.2 hσ.le), inv_mul_le_iff₀ hσ, mul_one]
  have hint_ind : ∀ r, r ≤ R' →
      IntegrableOn (fun _ => (1 : ℝ)) (closedBall (0 : Amb n ℓ) r) V.weight := fun r hr =>
    integrableOn_const ((measure_mono (closedBall_subset_closedBall hr)).trans_lt hμR').ne
  have hLi_int : ∫ x, Li x ∂V.weight =
      (σ ^ n)⁻¹ * (V.weight (closedBall 0 σ)).toReal - (V.weight (closedBall 0 1)).toReal := by
    have heq : Li = fun x => (σ ^ n)⁻¹ *
        (closedBall (0 : Amb n ℓ) σ).indicator (fun _ => (1 : ℝ)) x -
        (closedBall (0 : Amb n ℓ) 1).indicator (fun _ => (1 : ℝ)) x := by
      funext x
      rw [hLi_formula x]
      simp only [indicator, mem_closedBall, dist_zero_right]
    rw [heq, integral_sub, integral_const_mul, integral_indicator measurableSet_closedBall,
      integral_indicator measurableSet_closedBall, setIntegral_const, setIntegral_const]
    · simp [Measure.real]
    · exact ((integrable_indicator_iff measurableSet_closedBall).2
        (hint_ind σ (by linarith))).const_mul _
    · exact (integrable_indicator_iff measurableSet_closedBall).2 (hint_ind 1 hR'1.le)
  obtain ⟨Iann, hIanndef⟩ : ∃ Iann : Amb n ℓ → ℝ,
      Iann = fun x => ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) := ⟨_, rfl⟩
  have hAnnm : MeasurableSet (closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hpt : ∀ x, q x * (Li x - n * Fi x) =
      -((closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ).indicator Iann x) := by
    intro x
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    rw [hLi_formula x, hFi_formula x]
    by_cases hxσ : ‖x‖ ≤ σ
    · have hxA : x ∉ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ := fun h =>
        h.2 (by rw [mem_closedBall, dist_zero_right]; exact hxσ)
      rw [ite_eq_left hxσ, ite_eq_left hxσ, ite_eq_left (le_trans hxσ hσ1), indicator_of_notMem hxA, inv_pow]
      field_simp
      ring
    · by_cases hx1 : ‖x‖ ≤ 1
      · have hx0 : 0 < ‖x‖ := lt_trans hσ (not_le.1 hxσ)
        have hxA : x ∈ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ :=
          ⟨by rw [mem_closedBall, dist_zero_right]; exact hx1,
            by rw [mem_closedBall, dist_zero_right]; exact hxσ⟩
        rw [ite_eq_right hxσ, ite_eq_right hxσ, ite_eq_left hx1, ite_eq_left hx1, indicator_of_mem hxA]
        simp only [hqdef, hIanndef]
        rw [pow_add, inv_pow]
        field_simp
        ring
      · have hxA : x ∉ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ := fun h =>
          hx1 (by have := h.1; rwa [mem_closedBall, dist_zero_right] at this)
        rw [ite_eq_right hxσ, ite_eq_right hxσ, ite_eq_right hx1, ite_eq_right hx1, indicator_of_notMem hxA]
        ring
  have hq_int : ∫ x, q x * (Li x - n * Fi x) ∂V.weight =
      -∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ, Iann x ∂V.weight := by
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_neg, integral_indicator hAnnm]
  have hδ0 : 0 ≤ δ := by
    have h1 := hHδ σ ⟨le_rfl, hσ1⟩
    have h2 : 0 ≤ ∫ x in closedBall (0 : Amb n ℓ) σ, ‖H x‖ ∂V.weight :=
      setIntegral_nonneg measurableSet_closedBall fun x _ => norm_nonneg _
    have h3 : 0 < σ ^ (n - 1) := pow_pos hσ _
    by_contra h
    push Not at h
    have : δ * σ ^ (n - 1) < 0 := mul_neg_of_neg_of_pos h h3
    linarith
  have hHB1 : IntegrableOn (fun x => ‖H x‖) (closedBall (0 : Amb n ℓ) 1) V.weight :=
    (hHint.mono_set (closedBall_subset_closedBall hR'1.le)).norm
  have hP3 := conicalLayerCake V.weight (fun x => ‖H x‖) (n - 1) σ 1 δ hσ hσ1 hμ1
    (fun x => norm_nonneg _) hHB1 hHδ
  have hb1 : IntegrableOn (fun x => (σ ^ n)⁻¹ * σ / n * ‖H x‖) (closedBall (0 : Amb n ℓ) σ)
      V.weight :=
    ((hHint.mono_set (closedBall_subset_closedBall (by linarith))).norm.const_mul
      ((σ ^ n)⁻¹ * σ / n))
  have hb2 : IntegrableOn (fun x => (‖x‖ ^ (n - 1))⁻¹ / n * ‖H x‖)
      (closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ) V.weight := by
    refine Integrable.mono' ((hHB1.mono_set sdiff_subset).const_mul ((σ ^ (n - 1))⁻¹ / n)) ?_ ?_
    · exact (((measurable_norm.pow_const _).inv.div_const _).aestronglyMeasurable).mul
        (hHB1.mono_set sdiff_subset).aestronglyMeasurable
    · refine (ae_restrict_mem hAnnm).mono fun x hx => ?_
      have hxσ : σ < ‖x‖ := by
        have := hx.2
        rwa [mem_closedBall, dist_zero_right, not_le] at this
      rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_norm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact inv_anti₀ (pow_pos hσ _) (pow_le_pow_left₀ hσ.le hxσ.le _)
  obtain ⟨b, hbdef⟩ : ∃ b : Amb n ℓ → ℝ, b = fun x =>
      (closedBall (0 : Amb n ℓ) σ).indicator (fun x => (σ ^ n)⁻¹ * σ / n * ‖H x‖) x +
      (closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ).indicator
        (fun x => (‖x‖ ^ (n - 1))⁻¹ / n * ‖H x‖) x := ⟨_, rfl⟩
  have hb_int : Integrable b V.weight := by
    rw [hbdef]
    exact ((integrable_indicator_iff measurableSet_closedBall).2 hb1).add
      ((integrable_indicator_iff hAnnm).2 hb2)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hFi_nonneg : ∀ x, 0 ≤ Fi x := by
    intro x
    rw [hFi_formula x]
    split_ifs with h1 h2
    · apply div_nonneg _ hn'.le
      rw [sub_nonneg]
      exact one_le_pow₀ hσ1'
    · push Not at h1
      apply div_nonneg _ hn'.le
      rw [sub_nonneg]
      exact one_le_pow₀ (one_le_inv_iff₀.2 ⟨lt_trans hσ h1, h2⟩)
    · exact le_rfl
  have hbpt : ∀ x, ‖Fi x * inner ℝ x (H x)‖ ≤ b x := by
    intro x
    rw [norm_mul, Real.norm_of_nonneg (hFi_nonneg x)]
    have hin : ‖inner ℝ x (H x)‖ ≤ ‖x‖ * ‖H x‖ := norm_inner_le_norm _ _
    rw [hbdef]
    by_cases hxσ : ‖x‖ ≤ σ
    · have hmem : x ∈ closedBall (0 : Amb n ℓ) σ := by
        rw [mem_closedBall, dist_zero_right]; exact hxσ
      have hnmem : x ∉ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ := fun h => h.2 hmem
      simp only [indicator_of_mem hmem, indicator_of_notMem hnmem, add_zero]
      rw [hFi_formula x, ite_eq_left hxσ]
      calc ((σ⁻¹) ^ n - 1) / n * ‖inner ℝ x (H x)‖ ≤ ((σ⁻¹) ^ n) / n * (σ * ‖H x‖) := by
            apply mul_le_mul (div_le_div_of_nonneg_right (by linarith) hn'.le)
              (hin.trans (mul_le_mul_of_nonneg_right hxσ (norm_nonneg _))) (norm_nonneg _)
              (by positivity)
        _ = (σ ^ n)⁻¹ * σ / n * ‖H x‖ := by rw [inv_pow]; ring
    · push Not at hxσ
      by_cases hx1 : ‖x‖ ≤ 1
      · have hx0 : 0 < ‖x‖ := lt_trans hσ hxσ
        have hmem : x ∈ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ :=
          ⟨by rw [mem_closedBall, dist_zero_right]; exact hx1,
            by rw [mem_closedBall, dist_zero_right, not_le]; exact hxσ⟩
        have hnmem : x ∉ closedBall (0 : Amb n ℓ) σ := fun h => hmem.2 h
        simp only [indicator_of_mem hmem, indicator_of_notMem hnmem, zero_add]
        rw [hFi_formula x, ite_eq_right (not_le.2 hxσ), ite_eq_left hx1]
        calc ((‖x‖⁻¹) ^ n - 1) / n * ‖inner ℝ x (H x)‖ ≤
              ((‖x‖⁻¹) ^ n) / n * (‖x‖ * ‖H x‖) := by
              apply mul_le_mul (div_le_div_of_nonneg_right (by linarith) hn'.le) hin
                (norm_nonneg _) (by positivity)
          _ = (‖x‖ ^ (n - 1))⁻¹ / n * ‖H x‖ := by
              rw [inv_pow]
              have : ‖x‖ ^ n = ‖x‖ ^ (n - 1) * ‖x‖ := (pow_sub_one_mul hn0 _).symm
              rw [this]
              field_simp
      · push Not at hx1
        have hnmem1 : x ∉ closedBall (0 : Amb n ℓ) σ := fun h => by
          rw [mem_closedBall, dist_zero_right] at h; linarith
        have hnmem2 : x ∉ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ := fun h => by
          have := h.1; rw [mem_closedBall, dist_zero_right] at this; linarith
        simp only [indicator_of_notMem hnmem1, indicator_of_notMem hnmem2, add_zero]
        rw [hFi_formula x, ite_eq_right (not_le.2 hxσ), ite_eq_right (not_le.2 hx1)]
        simp
  have hlog : 0 ≤ Real.log σ⁻¹ := Real.log_nonneg hσ1'
  have hbint_val : ∫ x, b x ∂V.weight ≤ δ * (2 + Real.log σ⁻¹) := by
    rw [hbdef, integral_add ((integrable_indicator_iff measurableSet_closedBall).2 hb1)
      ((integrable_indicator_iff hAnnm).2 hb2), integral_indicator measurableSet_closedBall,
      integral_indicator hAnnm]
    have e1 : ∫ x in closedBall (0 : Amb n ℓ) σ, (σ ^ n)⁻¹ * σ / n * ‖H x‖ ∂V.weight ≤ δ / n := by
      rw [integral_const_mul]
      calc (σ ^ n)⁻¹ * σ / n * ∫ x in closedBall (0 : Amb n ℓ) σ, ‖H x‖ ∂V.weight ≤
            (σ ^ n)⁻¹ * σ / n * (δ * σ ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left (hHδ σ ⟨le_rfl, hσ1⟩) (by positivity)
        _ = δ / n := by
          have : σ ^ n = σ ^ (n - 1) * σ := (pow_sub_one_mul hn0 σ).symm
          rw [this]
          field_simp
    have e2 : ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ,
        (‖x‖ ^ (n - 1))⁻¹ / n * ‖H x‖ ∂V.weight ≤
        δ * (1 + ((n - 1 : ℕ) : ℝ) * Real.log σ⁻¹) / n := by
      have hfun : (fun x : Amb n ℓ => (‖x‖ ^ (n - 1))⁻¹ / n * ‖H x‖) =
          fun x => (1 / (n : ℝ)) * ((‖x‖ ^ (n - 1))⁻¹ * ‖H x‖) := by
        funext x; ring
      rw [hfun, integral_const_mul]
      have h := hP3
      rw [one_div σ] at h
      calc 1 / (n : ℝ) * ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ,
            (‖x‖ ^ (n - 1))⁻¹ * ‖H x‖ ∂V.weight ≤
            1 / (n : ℝ) * (δ * (1 + ((n - 1 : ℕ) : ℝ) * Real.log σ⁻¹)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    calc _ ≤ δ / n + δ * (1 + ((n - 1 : ℕ) : ℝ) * Real.log σ⁻¹) / n := add_le_add e1 e2
      _ ≤ δ * (2 + Real.log σ⁻¹) := by
        rw [Nat.cast_sub hn, Nat.cast_one, ← add_div, div_le_iff₀ hn']
        have hkey : (2 + Real.log σ⁻¹) * n - (2 + (n - 1) * Real.log σ⁻¹) =
            2 * n - 2 + Real.log σ⁻¹ := by ring
        have hle : 2 + (n - 1) * Real.log σ⁻¹ ≤ (2 + Real.log σ⁻¹) * n := by linarith
        calc δ + δ * (1 + (n - 1) * Real.log σ⁻¹) = δ * (2 + (n - 1) * Real.log σ⁻¹) := by ring
          _ ≤ δ * ((2 + Real.log σ⁻¹) * n) := mul_le_mul_of_nonneg_left hle hδ0
          _ = δ * (2 + Real.log σ⁻¹) * n := by ring
  have hE : |∫ x, Fi x * inner ℝ x (H x) ∂V.weight| ≤ δ * (2 + Real.log σ⁻¹) := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le hb_int (Eventually.of_forall hbpt)).trans hbint_val
  rw [hLi_int, hq_int] at hlimid
  have hIeq : ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ,
      ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ∂V.weight =
      ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ, Iann x ∂V.weight := by
    rw [hIanndef]
  rw [hIeq, div_eq_inv_mul]
  have hfinal : ((V.weight (closedBall 0 1)).toReal - (σ ^ n)⁻¹ * (V.weight (closedBall 0 σ)).toReal) -
      ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ, Iann x ∂V.weight =
      ∫ x, Fi x * inner ℝ x (H x) ∂V.weight := by linarith
  rw [hfinal]
  exact hE

private theorem conicalTestFunctionEstimate : ∀ {n ℓ : ℕ} (_hn : 1 ≤ n) {U : Set (Amb n ℓ)} (V : Varifold n U) (p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ)) (H : Amb n ℓ → Amb n ℓ) (_hLoc : LocallyIntegrableOn H U V.weight) (_hdiv : HasTangentDivergence V p H) (_hT1 : AEStronglyMeasurable p V.weight) (_hT2 : ∀ᵐ x ∂V.weight, ∃ P : Submodule ℝ (Amb n ℓ), Module.finrank ℝ P = n ∧ p x = P.starProjection) (_hPx : ∀ x, ‖x - p x x‖ ≤ ‖x‖) (_hPi : ∀ x, inner ℝ x (x - p x x) = ‖x - p x x‖ ^ 2) (_hB1 : closedBall (0 : Amb n ℓ) 1 ⊆ U) (lam a b τ ρ κ ε : ℝ) (ξ : Amb n ℓ) (_hlam : 0 < lam) (_hlama : lam ≤ τ * a) (_hb1 : b ≤ 1) (_hτ : 0 < τ) (_hτ1 : τ ≤ 1) (_hρ : 0 < ρ) (_hε : 0 < ε) (χ φ : ℝ → ℝ) (_hχ : ContDiff ℝ 1 χ) (_hφ : ContDiff ℝ 1 φ) (_hχb : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) (_hφb : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) (_hTV : ∀ α β, α ≤ β → ∫ u in α..β, |deriv χ u| ≤ 2) (_hφ' : ∀ t, |deriv φ t| ≤ κ / ρ) (_hφ2 : ∀ t, 2 * ρ ≤ t → φ t = 0) (_hgcd : ContDiff ℝ 1 (fun y : Amb n ℓ => χ ‖y‖ * φ ‖y - ξ‖)) (_hgs : ∀ y : Amb n ℓ, χ ‖y‖ * φ ‖y - ξ‖ ≠ 0 → a < ‖y‖ ∧ ‖y‖ < b),
    |(τ ^ n)⁻¹ * ∫ x, χ ‖τ⁻¹ • x‖ * φ ‖τ⁻¹ • x - ξ‖ ∂V.weight -
            ∫ x, χ ‖x‖ * φ ‖x - ξ‖ ∂V.weight| ≤
          (2 + 2 * κ * ε) * ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
              ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ∂V.weight +
          2 * κ / ε * ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam, (‖x‖ ^ n)⁻¹ ∂V.weight +
          4 * ρ * ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
              (‖x‖ ^ (n - 1))⁻¹ * ‖H x‖ ∂V.weight := by
  intro n ℓ hn U V p H hLoc hdiv hT1 hT2 hPx hPi hB1 lam a b τ ρ κ ε ξ hlam hlama hb1 hτ hτ1 hρ hε χ φ hχ hφ hχb hφb hTV hφ' hφ2 hgcd hgs
  have hτ1' : (1 : ℝ) ≤ τ⁻¹ := one_le_inv_iff₀.2 ⟨hτ, hτ1⟩
  have hn0 : n ≠ 0 := by omega
  have ha : 0 < a := by
    have : 0 < τ * a := lt_of_lt_of_le hlam hlama
    exact pos_of_mul_pos_right this hτ.le
  have hlama' : τ⁻¹ * lam ≤ a := by
    rw [inv_mul_le_iff₀ hτ]; exact hlama
  have hκ : 0 ≤ κ := by
    have h2 : 0 ≤ κ / ρ := le_trans (abs_nonneg _) (hφ' 0)
    rcases div_nonneg_iff.1 h2 with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 hρ)
  obtain ⟨g, hgdef⟩ : ∃ g : Amb n ℓ → ℝ, g = fun y => χ ‖y‖ * φ ‖y - ξ‖ := ⟨_, rfl⟩
  have hgcd' : ContDiff ℝ 1 g := by rw [hgdef]; exact hgcd
  have hgc : Continuous g := hgcd'.continuous
  have hgs' : ∀ y, g y ≠ 0 → a < ‖y‖ ∧ ‖y‖ < b ∧ ‖y - ξ‖ < 2 * ρ := by
    intro y hy
    rw [hgdef] at hy
    refine ⟨(hgs y hy).1, (hgs y hy).2, ?_⟩
    by_contra h
    push Not at h
    exact hy (by simp only; rw [hφ2 _ h, mul_zero])
  have hgb : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := by
    intro y
    rw [hgdef]
    exact ⟨mul_nonneg (hχb _).1 (hφb _).1,
      mul_le_one_of_nonneg (hχb _).2 (hφb _).1 (hφb _).2⟩
  have htsupp : tsupport g ⊆ {y : Amb n ℓ | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} := by
    refine closure_minimal (fun y hy => ?_)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    have := hgs' y hy
    exact ⟨this.1.le, this.2.1.le⟩
  have htsuppb : tsupport g ⊆ closedBall 0 b := fun y hy => by
    rw [mem_closedBall, dist_zero_right]; exact (htsupp hy).2
  have hballb : closedBall (0 : Amb n ℓ) b ⊆ U :=
    (closedBall_subset_closedBall hb1).trans hB1
  have hFermat : ∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → ∀ t, deriv f t ≠ 0 → f t ≠ 0 := by
    intro f hf t hd hft
    apply hd
    apply IsLocalMin.deriv_eq_zero
    exact Filter.Eventually.of_forall fun u => by rw [hft]; exact hf u
  have hnormd : ∀ y : Amb n ℓ, y ≠ 0 →
      HasFDerivAt (fun z : Amb n ℓ => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    intro y hy
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h := (Real.hasDerivAt_sqrt (pow_pos hr 2).ne').comp_hasFDerivAt y
      (hasFDerivAt_id y).norm_sq
    convert h using 1
    · funext z; simp [Real.sqrt_sq (norm_nonneg _)]
    · ext v; simp [Real.sqrt_sq hr.le]; field_simp
  have hχd : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hgderiv : ∀ y : Amb n ℓ, y ≠ 0 → y ≠ ξ → ∀ v, fderiv ℝ g y v =
      deriv χ ‖y‖ * φ ‖y - ξ‖ * (‖y‖⁻¹ * inner ℝ y v) +
        χ ‖y‖ * (deriv φ ‖y - ξ‖ * (‖y - ξ‖⁻¹ * inner ℝ (y - ξ) v)) := by
    intro y hy0 hyξ v
    have h1 : HasFDerivAt (fun z : Amb n ℓ => χ ‖z‖) (deriv χ ‖y‖ • (‖y‖⁻¹ • innerSL ℝ y)) y :=
      (hχd ‖y‖).hasDerivAt.comp_hasFDerivAt y (hnormd y hy0)
    have h2' : HasFDerivAt (fun z : Amb n ℓ => ‖z - ξ‖)
        ((‖y - ξ‖⁻¹ • innerSL ℝ (y - ξ)).comp (ContinuousLinearMap.id ℝ (Amb n ℓ))) y :=
      (hnormd (y - ξ) (sub_ne_zero.2 hyξ)).comp y (hasFDerivAt_sub_const ξ)
    have h2 : HasFDerivAt (fun z : Amb n ℓ => φ ‖z - ξ‖)
        (deriv φ ‖y - ξ‖ • ((‖y - ξ‖⁻¹ • innerSL ℝ (y - ξ)).comp
          (ContinuousLinearMap.id ℝ (Amb n ℓ)))) y :=
      (hφd ‖y - ξ‖).hasDerivAt.comp_hasFDerivAt y h2'
    have h3 : HasFDerivAt g (χ ‖y‖ • (deriv φ ‖y - ξ‖ • ((‖y - ξ‖⁻¹ • innerSL ℝ (y - ξ)).comp
          (ContinuousLinearMap.id ℝ (Amb n ℓ)))) +
        φ ‖y - ξ‖ • (deriv χ ‖y‖ • (‖y‖⁻¹ • innerSL ℝ y))) y := by
      rw [hgdef]; exact h1.mul h2
    rw [h3.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
    ring
  have hP1 := conicalFirstVariation hn V p H hLoc hdiv hT1 hT2 hPx g b τ hgcd' htsuppb hballb hτ hτ1
  have hAm : MeasurableSet (closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hμ1 : V.weight (closedBall 0 1) < ⊤ := by
    exact lt_top_iff_ne_top.2 (V.weight_finite_on_compact _ (isCompact_closedBall 0 1) hB1)
  have hμA : V.weight (closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt hμ1
  have hHB1 : IntegrableOn H (closedBall (0 : Amb n ℓ) 1) V.weight :=
    hLoc.integrableOn_compact_subset hB1 (isCompact_closedBall 0 1)
  have hray : ∀ (x : Amb n ℓ), x ≠ 0 → ∀ s : ℝ, ‖s • x - ξ‖ < 2 * ρ →
      s ∈ Ioo (inner ℝ x ξ / ‖x‖ ^ 2 - 2 * ρ / ‖x‖) (inner ℝ x ξ / ‖x‖ ^ 2 + 2 * ρ / ‖x‖) := by
    intro x hx s hs
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : |inner ℝ (s • x - ξ) x| ≤ ‖s • x - ξ‖ * ‖x‖ := abs_real_inner_le_norm _ _
    have h2 : inner ℝ (s • x - ξ) x = ‖x‖ ^ 2 * (s - inner ℝ x ξ / ‖x‖ ^ 2) := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
      field_simp
    rw [h2, abs_mul, abs_of_pos (pow_pos hr 2)] at h1
    have h3 : ‖x‖ * (|s - inner ℝ x ξ / ‖x‖ ^ 2| * ‖x‖) < ‖x‖ * (2 * ρ) := by
      calc ‖x‖ * (|s - inner ℝ x ξ / ‖x‖ ^ 2| * ‖x‖) =
            ‖x‖ ^ 2 * |s - inner ℝ x ξ / ‖x‖ ^ 2| := by ring
        _ ≤ ‖s • x - ξ‖ * ‖x‖ := h1
        _ < 2 * ρ * ‖x‖ := mul_lt_mul_of_pos_right hs hr
        _ = ‖x‖ * (2 * ρ) := by ring
    have h4 : |s - inner ℝ x ξ / ‖x‖ ^ 2| < 2 * ρ / ‖x‖ := by
      rw [lt_div_iff₀ hr]
      exact lt_of_mul_lt_mul_left h3 hr.le
    rw [abs_lt] at h4
    constructor <;> linarith [h4.1, h4.2]
  have hind_int : ∀ (c R : ℝ), 0 ≤ R → ∫ s in (1 : ℝ)..τ⁻¹,
      (Ioo (c - R) (c + R)).indicator (fun _ => (1 : ℝ)) s ≤ 2 * R := by
    intro c R hR
    rw [intervalIntegral.integral_of_le hτ1', setIntegral_indicator measurableSet_Ioo,
      setIntegral_const, smul_eq_mul, mul_one]
    calc volume.real (Ioc 1 τ⁻¹ ∩ Ioo (c - R) (c + R)) ≤ volume.real (Ioo (c - R) (c + R)) :=
          measureReal_mono inter_subset_right measure_Ioo_lt_top.ne
      _ = 2 * R := by rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
  have hind_ii : ∀ (c R : ℝ), IntervalIntegrable
      ((Ioo (c - R) (c + R)).indicator (fun _ => (1 : ℝ))) volume 1 τ⁻¹ := by
    intro c R
    rw [intervalIntegrable_iff, uIoc_of_le hτ1']
    exact (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioo
  have hχ'c : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hTVr : ∀ r : ℝ, 0 < r → ∫ s in (1 : ℝ)..τ⁻¹, |deriv χ (r * s)| ≤ 2 / r := by
    intro r hr
    rw [intervalIntegral.integral_comp_mul_left (fun u => |deriv χ u|) hr.ne', smul_eq_mul]
    calc r⁻¹ * ∫ u in r * 1..r * τ⁻¹, |deriv χ u| ≤ r⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left (hTV _ _ (mul_le_mul_of_nonneg_left hτ1' hr.le))
            (by positivity)
      _ = 2 / r := by ring
  have hsle : ∀ s r : ℝ, 0 < r → s * r ≤ 1 → s ≤ r⁻¹ := by
    intro s r hr h
    calc s = s * r / r := by field_simp
      _ ≤ 1 / r := div_le_div_of_nonneg_right h hr.le
      _ = r⁻¹ := one_div r
  have hJb : ∀ x : Amb n ℓ,
      ‖∫ s in (1 : ℝ)..τ⁻¹, s ^ n * fderiv ℝ g (s • x) (x - p x x)‖ ≤
      (closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam).indicator (fun x =>
        (2 + 2 * κ * ε) * (‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2)) +
          2 * κ / ε * (‖x‖ ^ n)⁻¹) x := by
    intro x
    by_cases hxA : x ∈ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam
    · rw [indicator_of_mem hxA]
      have hx1 : ‖x‖ ≤ 1 := by
        have := hxA.1; rwa [mem_closedBall, dist_zero_right] at this
      have hxl : lam < ‖x‖ := by
        have := hxA.2; rwa [mem_closedBall, dist_zero_right, not_le] at this
      have hr : 0 < ‖x‖ := lt_trans hlam hxl
      have hx0 : x ≠ 0 := norm_pos_iff.1 hr
      obtain ⟨xp, hxpdef⟩ : ∃ xp : Amb n ℓ, xp = x - p x x := ⟨_, rfl⟩
      rw [← hxpdef]
      have hxpi : inner ℝ x xp = ‖xp‖ ^ 2 := by rw [hxpdef]; exact hPi x
      have hxpn : ‖xp‖ ≤ ‖x‖ := by rw [hxpdef]; exact hPx x
      obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = inner ℝ x ξ / ‖x‖ ^ 2 := ⟨_, rfl⟩
      obtain ⟨ind, hinddef⟩ : ∃ ind : ℝ → ℝ, ind =
          (Ioo (c - 2 * ρ / ‖x‖) (c + 2 * ρ / ‖x‖)).indicator (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
      have hind0 : ∀ s, 0 ≤ ind s := fun s => by
        rw [hinddef]; exact indicator_nonneg (fun _ _ => zero_le_one) _
      have hDg : ∀ s : ℝ, 0 < s → s • x ≠ ξ →
          |fderiv ℝ g (s • x) xp| ≤ |deriv χ (‖x‖ * s)| * (‖xp‖ ^ 2 / ‖x‖) +
            κ / ρ * ‖xp‖ * ind s := by
        intro s hs0 hsξ
        have hnsx : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
        have e1 : ‖s • x‖⁻¹ * inner ℝ (s • x) xp = ‖xp‖ ^ 2 / ‖x‖ := by
          rw [hnsx, real_inner_smul_left, hxpi]
          field_simp
        have hne : 0 < ‖s • x - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hsξ)
        have e2 : |‖s • x - ξ‖⁻¹ * inner ℝ (s • x - ξ) xp| ≤ ‖xp‖ := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hne)]
          calc ‖s • x - ξ‖⁻¹ * |inner ℝ (s • x - ξ) xp| ≤
                ‖s • x - ξ‖⁻¹ * (‖s • x - ξ‖ * ‖xp‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
            _ = ‖xp‖ := by field_simp
        have e3 : |deriv φ ‖s • x - ξ‖| ≤ κ / ρ * ind s := by
          by_cases hd : deriv φ ‖s • x - ξ‖ = 0
          · rw [hd, abs_zero]
            exact mul_nonneg (div_nonneg hκ hρ.le) (hind0 s)
          · have hφne := hFermat φ (fun t => (hφb t).1) _ hd
            have hlt : ‖s • x - ξ‖ < 2 * ρ := by
              by_contra h
              push Not at h
              exact hφne (hφ2 _ h)
            have hmem := hray x hx0 s hlt
            rw [← hcdef] at hmem
            rw [hinddef, indicator_of_mem hmem, mul_one]
            exact hφ' _
        rw [hgderiv (s • x) (smul_ne_zero hs0.ne' hx0) hsξ xp, e1]
        calc |deriv χ ‖s • x‖ * φ ‖s • x - ξ‖ * (‖xp‖ ^ 2 / ‖x‖) +
              χ ‖s • x‖ * (deriv φ ‖s • x - ξ‖ * (‖s • x - ξ‖⁻¹ * inner ℝ (s • x - ξ) xp))| ≤
              |deriv χ ‖s • x‖ * φ ‖s • x - ξ‖ * (‖xp‖ ^ 2 / ‖x‖)| +
              |χ ‖s • x‖ * (deriv φ ‖s • x - ξ‖ * (‖s • x - ξ‖⁻¹ * inner ℝ (s • x - ξ) xp))| :=
              abs_add_le _ _
          _ ≤ |deriv χ (‖x‖ * s)| * (‖xp‖ ^ 2 / ‖x‖) + κ / ρ * ‖xp‖ * ind s := by
              apply add_le_add
              · rw [abs_mul, abs_mul, abs_of_nonneg (hφb _).1,
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖xp‖ ^ 2 / ‖x‖), hnsx, mul_comm s]
                calc |deriv χ (‖x‖ * s)| * φ ‖s • x - ξ‖ * (‖xp‖ ^ 2 / ‖x‖) ≤
                      |deriv χ (‖x‖ * s)| * 1 * (‖xp‖ ^ 2 / ‖x‖) := by
                      gcongr
                      exact (hφb _).2
                  _ = _ := by ring
              · rw [abs_mul, abs_mul, abs_of_nonneg (hχb _).1]
                calc χ ‖s • x‖ * (|deriv φ ‖s • x - ξ‖| *
                      |‖s • x - ξ‖⁻¹ * inner ℝ (s • x - ξ) xp|) ≤
                      1 * ((κ / ρ * ind s) * ‖xp‖) :=
                      mul_le_mul (hχb _).2 (mul_le_mul e3 e2 (abs_nonneg _)
                        (mul_nonneg (div_nonneg hκ hρ.le) (hind0 s))) (by positivity) zero_le_one
                  _ = κ / ρ * ‖xp‖ * ind s := by ring
      have hpt : ∀ᵐ s ∂volume, s ∈ Ioc (1 : ℝ) τ⁻¹ → ‖s ^ n * fderiv ℝ g (s • x) xp‖ ≤
          (‖x‖ ^ n)⁻¹ * (|deriv χ (‖x‖ * s)| * (‖xp‖ ^ 2 / ‖x‖) + κ / ρ * ‖xp‖ * ind s) := by
        have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ {s : ℝ | s • x = ξ} := by
          have hsub : {s : ℝ | s • x = ξ}.Subsingleton := by
            intro s1 hs1 s2 hs2
            have h : s1 • x = s2 • x := hs1.trans hs2.symm
            exact smul_left_injective ℝ hx0 h
          exact measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero volume)
        filter_upwards [hnull] with s hsξ hs
        have hs0 : 0 < s := by linarith [hs.1]
        have hB0 : 0 ≤ (‖x‖ ^ n)⁻¹ * (|deriv χ (‖x‖ * s)| * (‖xp‖ ^ 2 / ‖x‖) +
            κ / ρ * ‖xp‖ * ind s) := by
          apply mul_nonneg (by positivity)
          exact add_nonneg (by positivity) (mul_nonneg (by positivity) (hind0 s))
        by_cases hsupp : s • x ∈ tsupport g
        · have hnsx : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
          have hsr : s * ‖x‖ ≤ 1 := by
            have := (htsupp hsupp).2
            rw [hnsx] at this
            linarith
          have hsn : s ^ n ≤ (‖x‖ ^ n)⁻¹ := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ hs0.le (hsle s ‖x‖ hr hsr) n
          rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hs0.le n), Real.norm_eq_abs]
          exact mul_le_mul hsn (hDg s hs0 hsξ) (abs_nonneg _) (by positivity)
        · rw [fderiv_of_notMem_tsupport ℝ hsupp]
          simpa using hB0
      have hbii : IntervalIntegrable (fun s => (‖x‖ ^ n)⁻¹ *
          (|deriv χ (‖x‖ * s)| * (‖xp‖ ^ 2 / ‖x‖) + κ / ρ * ‖xp‖ * ind s)) volume 1 τ⁻¹ := by
        apply IntervalIntegrable.const_mul
        apply IntervalIntegrable.add
        · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
        · rw [hinddef]; exact (hind_ii _ _).const_mul _
      have hJx := intervalIntegral.norm_integral_le_of_norm_le hτ1' hpt hbii
      have hbval : ∫ s in (1 : ℝ)..τ⁻¹, (‖x‖ ^ n)⁻¹ *
          (|deriv χ (‖x‖ * s)| * (‖xp‖ ^ 2 / ‖x‖) + κ / ρ * ‖xp‖ * ind s) ≤
          (‖x‖ ^ n)⁻¹ * (‖xp‖ ^ 2 / ‖x‖ * (2 / ‖x‖) + κ / ρ * ‖xp‖ * (2 * (2 * ρ / ‖x‖))) := by
        rw [intervalIntegral.integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (by rw [hinddef]; exact (hind_ii _ _).const_mul _),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        apply add_le_add
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hTVr _ hr) (by positivity)
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hinddef]
          exact hind_int c _ (by positivity)
      refine hJx.trans (hbval.trans ?_)
      obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = ‖xp‖ / ‖x‖ := ⟨_, rfl⟩
      have hu : ‖xp‖ = u * ‖x‖ := by rw [hudef]; field_simp
      rw [hu]
      have hL : (‖x‖ ^ n)⁻¹ * ((u * ‖x‖) ^ 2 / ‖x‖ * (2 / ‖x‖) +
          κ / ρ * (u * ‖x‖) * (2 * (2 * ρ / ‖x‖))) = (‖x‖ ^ n)⁻¹ * (2 * u ^ 2 + 4 * κ * u) := by
        field_simp
        ring
      have hR : (2 + 2 * κ * ε) * ((u * ‖x‖) ^ 2 / ‖x‖ ^ (n + 2)) + 2 * κ / ε * (‖x‖ ^ n)⁻¹ =
          (‖x‖ ^ n)⁻¹ * ((2 + 2 * κ * ε) * u ^ 2 + 2 * κ / ε) := by
        rw [pow_add]
        field_simp
      rw [hL, hR]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsq : (2 + 2 * κ * ε) * u ^ 2 + 2 * κ / ε - (2 * u ^ 2 + 4 * κ * u) =
          2 * κ * (ε * u - 1) ^ 2 / ε := by
        field_simp
        ring
      have : 0 ≤ 2 * κ * (ε * u - 1) ^ 2 / ε := by positivity
      linarith
    · rw [indicator_of_notMem hxA]
      rw [norm_le_zero_iff]
      rw [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_closedBall, dist_zero_right,
        not_and, not_not] at hxA
      by_cases hx1 : ‖x‖ ≤ 1
      · have hxl := hxA hx1
        rw [intervalIntegral.integral_of_le hτ1', integral_Ioc_eq_integral_Ioo]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs
        have hs0 : 0 < s := by linarith [hs.1]
        have hnot : s • x ∉ tsupport g := by
          intro h
          have h1 := (htsupp h).1
          rw [norm_smul, Real.norm_of_nonneg hs0.le] at h1
          have h2 : s * ‖x‖ < τ⁻¹ * lam := by
            calc s * ‖x‖ ≤ s * lam := mul_le_mul_of_nonneg_left hxl hs0.le
              _ < τ⁻¹ * lam := mul_lt_mul_of_pos_right hs.2 hlam
          linarith
        rw [fderiv_of_notMem_tsupport ℝ hnot]
        simp
      · push Not at hx1
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
        intro s hs
        rw [uIcc_of_le hτ1'] at hs
        have hs0 : 0 < s := by linarith [hs.1]
        have hnot : s • x ∉ tsupport g := by
          intro h
          have h1 := (htsupp h).2
          rw [norm_smul, Real.norm_of_nonneg hs0.le] at h1
          have h2 : 1 < s * ‖x‖ := by
            calc (1 : ℝ) < ‖x‖ := hx1
              _ = 1 * ‖x‖ := (one_mul _).symm
              _ ≤ s * ‖x‖ := mul_le_mul_of_nonneg_right hs.1 (norm_nonneg _)
          linarith
        simp only
        rw [fderiv_of_notMem_tsupport ℝ hnot]
        simp
  have hFb : ∀ x : Amb n ℓ,
      ‖(∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x)) * inner ℝ x (H x)‖ ≤
      (closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam).indicator
        (fun x => 4 * ρ * ((‖x‖ ^ (n - 1))⁻¹ * ‖H x‖)) x := by
    intro x
    by_cases hxA : x ∈ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam
    · rw [indicator_of_mem hxA, norm_mul]
      have hxl : lam < ‖x‖ := by
        have := hxA.2; rwa [mem_closedBall, dist_zero_right, not_le] at this
      have hr : 0 < ‖x‖ := lt_trans hlam hxl
      have hx0 : x ≠ 0 := norm_pos_iff.1 hr
      obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = inner ℝ x ξ / ‖x‖ ^ 2 := ⟨_, rfl⟩
      have hpt : ∀ᵐ s ∂volume, s ∈ Ioc (1 : ℝ) τ⁻¹ → ‖s ^ (n - 1) * g (s • x)‖ ≤
          (‖x‖ ^ (n - 1))⁻¹ *
            (Ioo (c - 2 * ρ / ‖x‖) (c + 2 * ρ / ‖x‖)).indicator (fun _ => (1 : ℝ)) s := by
        refine Eventually.of_forall fun s hs => ?_
        have hs0 : 0 < s := by linarith [hs.1]
        by_cases hgz : g (s • x) = 0
        · rw [hgz, mul_zero, norm_zero]
          exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
        · have hsupp := hgs' _ hgz
          have hnsx : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
          have hsr : s * ‖x‖ ≤ 1 := by rw [← hnsx]; linarith [hsupp.2.1]
          have hmem := hray x hx0 s hsupp.2.2
          rw [← hcdef] at hmem
          rw [indicator_of_mem hmem, mul_one, norm_mul, Real.norm_of_nonneg (pow_nonneg hs0.le _),
            Real.norm_of_nonneg (hgb _).1]
          calc s ^ (n - 1) * g (s • x) ≤ (‖x‖ ^ (n - 1))⁻¹ * 1 := by
                apply mul_le_mul _ (hgb _).2 (hgb _).1 (by positivity)
                rw [← inv_pow]
                exact pow_le_pow_left₀ hs0.le (hsle s ‖x‖ hr hsr) _
            _ = _ := mul_one _
      have hFx := intervalIntegral.norm_integral_le_of_norm_le hτ1' hpt
        ((hind_ii _ _).const_mul _)
      rw [intervalIntegral.integral_const_mul] at hFx
      have hFx' : ‖∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x)‖ ≤
          (‖x‖ ^ (n - 1))⁻¹ * (2 * (2 * ρ / ‖x‖)) :=
        hFx.trans (mul_le_mul_of_nonneg_left (hind_int c _ (by positivity)) (by positivity))
      calc ‖∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x)‖ * ‖inner ℝ x (H x)‖ ≤
            (‖x‖ ^ (n - 1))⁻¹ * (2 * (2 * ρ / ‖x‖)) * (‖x‖ * ‖H x‖) :=
            mul_le_mul hFx' (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
        _ = 4 * ρ * ((‖x‖ ^ (n - 1))⁻¹ * ‖H x‖) := by
            field_simp
            ring
    · rw [indicator_of_notMem hxA]
      rw [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_closedBall, dist_zero_right,
        not_and, not_not] at hxA
      have hzero : ∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
          intervalIntegral.integral_zero]
        intro s hs
        rw [uIcc_of_le hτ1'] at hs
        have hs0 : 0 < s := by linarith [hs.1]
        have hgz : g (s • x) = 0 := by
          by_contra h
          have hsupp := hgs' _ h
          rw [norm_smul, Real.norm_of_nonneg hs0.le] at hsupp
          by_cases hx1 : ‖x‖ ≤ 1
          · have hxl := hxA hx1
            have : s * ‖x‖ ≤ τ⁻¹ * lam := mul_le_mul hs.2 hxl (norm_nonneg _) (by positivity)
            linarith [hsupp.1, hlama']
          · push Not at hx1
            have : 1 < s * ‖x‖ := by
              calc (1 : ℝ) < ‖x‖ := hx1
                _ = 1 * ‖x‖ := (one_mul _).symm
                _ ≤ s * ‖x‖ := mul_le_mul_of_nonneg_right hs.1 (norm_nonneg _)
            linarith [hsupp.2.1]
        simp only
        rw [hgz, mul_zero]
      rw [hzero, zero_mul, norm_zero]
  have happ : Continuous (fun p : (Amb n ℓ →L[ℝ] Amb n ℓ) × Amb n ℓ => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hperp_meas : AEStronglyMeasurable (fun x => x - p x x) V.weight :=
    aestronglyMeasurable_id.sub
      (happ.comp_aestronglyMeasurable (hT1.prodMk aestronglyMeasurable_id))
  have hf1m : AEStronglyMeasurable (fun x => ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2))
      V.weight :=
    ((hperp_meas.aemeasurable.norm.pow_const 2).div
      (measurable_norm.pow_const _).aemeasurable).aestronglyMeasurable
  have hbound_lam : ∀ x ∈ closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
      (‖x‖ ^ n)⁻¹ ≤ (lam ^ n)⁻¹ := by
    intro x hx
    have hxl : lam < ‖x‖ := by
      have := hx.2; rwa [mem_closedBall, dist_zero_right, not_le] at this
    exact inv_anti₀ (pow_pos hlam n) (pow_le_pow_left₀ hlam.le hxl.le n)
  have hf2int : IntegrableOn (fun x : Amb n ℓ => (‖x‖ ^ n)⁻¹)
      (closedBall 0 1 \ closedBall 0 lam) V.weight :=
    Measure.integrableOn_of_bounded (M := (lam ^ n)⁻¹) hμA.ne
      ((measurable_norm.pow_const n).inv.aestronglyMeasurable)
      ((ae_restrict_mem hAm).mono fun x hx => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hbound_lam x hx)
  have hf1int : IntegrableOn (fun x => ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2))
      (closedBall 0 1 \ closedBall 0 lam) V.weight :=
    Measure.integrableOn_of_bounded (M := (lam ^ n)⁻¹) hμA.ne hf1m
      ((ae_restrict_mem hAm).mono fun x hx => by
        have hxl : lam < ‖x‖ := by
          have := hx.2; rwa [mem_closedBall, dist_zero_right, not_le] at this
        have hr : 0 < ‖x‖ := lt_trans hlam hxl
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ≤ ‖x‖ ^ 2 / ‖x‖ ^ (n + 2) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hPx x) 2)
                (by positivity)
          _ = (‖x‖ ^ n)⁻¹ := by rw [pow_add]; field_simp
          _ ≤ (lam ^ n)⁻¹ := hbound_lam x hx)
  have hf3int : IntegrableOn (fun x => (‖x‖ ^ (n - 1))⁻¹ * ‖H x‖)
      (closedBall 0 1 \ closedBall 0 lam) V.weight := by
    refine Integrable.mono' ((hHB1.mono_set sdiff_subset).norm.const_mul ((lam ^ (n - 1))⁻¹)) ?_ ?_
    · exact ((measurable_norm.pow_const _).inv.aestronglyMeasurable).mul
        (hHB1.mono_set sdiff_subset).norm.aestronglyMeasurable
    · refine (ae_restrict_mem hAm).mono fun x hx => ?_
      have hxl : lam < ‖x‖ := by
        have := hx.2; rwa [mem_closedBall, dist_zero_right, not_le] at this
      rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_norm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hlam _) (pow_le_pow_left₀ hlam.le hxl.le _)) (norm_nonneg _)
  have hgint : Integrable g V.weight := by
    have hsupp : Function.support g ⊆ closedBall 0 1 := fun y hy => by
      have := hgs' y hy
      rw [mem_closedBall, dist_zero_right]
      linarith [this.2.1]
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    exact Measure.integrableOn_of_bounded (M := 1) hμ1.ne hgc.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hgb y).1]; exact (hgb y).2)
  have hgτint : Integrable (fun x => g (τ⁻¹ • x)) V.weight := by
    have hsupp : Function.support (fun x => g (τ⁻¹ • x)) ⊆ closedBall 0 1 := fun y hy => by
      have := hgs' _ hy
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le)] at this
      rw [mem_closedBall, dist_zero_right]
      have h1 : τ⁻¹ * ‖y‖ < 1 := lt_of_lt_of_le this.2.1 hb1
      rw [inv_mul_lt_iff₀ hτ, mul_one] at h1
      linarith
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    exact Measure.integrableOn_of_bounded (M := 1) hμ1.ne
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hgb _).1]; exact (hgb _).2)
  have e1 : (fun x : Amb n ℓ => χ ‖τ⁻¹ • x‖ * φ ‖τ⁻¹ • x - ξ‖) = fun x => g (τ⁻¹ • x) := by
    rw [hgdef]
  have e2 : (fun x : Amb n ℓ => χ ‖x‖ * φ ‖x - ξ‖) = g := hgdef.symm
  rw [e1, e2, ← integral_const_mul, ← integral_sub (hgτint.const_mul _) hgint, hP1]
  have hJint : ‖∫ x, (∫ s in (1 : ℝ)..τ⁻¹, s ^ n * fderiv ℝ g (s • x) (x - p x x))
      ∂V.weight‖ ≤
      (2 + 2 * κ * ε) * ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
          ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ∂V.weight +
      2 * κ / ε * ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam, (‖x‖ ^ n)⁻¹ ∂V.weight := by
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff hAm).2
      ((hf1int.const_mul _).add (hf2int.const_mul _))) (Eventually.of_forall hJb)).trans
      (le_of_eq ?_)
    rw [integral_indicator hAm]
    simp only [Pi.add_apply]
    rw [integral_add (hf1int.const_mul _) (hf2int.const_mul _),
      integral_const_mul, integral_const_mul]
  have hFint : ‖∫ x, (∫ s in (1 : ℝ)..τ⁻¹, s ^ (n - 1) * g (s • x)) * inner ℝ x (H x)
      ∂V.weight‖ ≤
      4 * ρ * ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
          (‖x‖ ^ (n - 1))⁻¹ * ‖H x‖ ∂V.weight := by
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff hAm).2
      (hf3int.const_mul _)) (Eventually.of_forall hFb)).trans (le_of_eq ?_)
    rw [integral_indicator hAm, integral_const_mul]
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add hJint hFint)


private theorem norm_sub_starProjection_le {n ℓ : ℕ}
    (p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ))
    (hp : ∀ x, ∃ T : Submodule ℝ (Amb n ℓ), p x = T.starProjection)
    (x : Amb n ℓ) : ‖x - p x x‖ ≤ ‖x‖ := by
  obtain ⟨Q, hQ⟩ := hp x
  rw [hQ]
  have h0 : inner ℝ (x - Q.starProjection x) (Q.starProjection x) = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
  have h2 : ‖x‖ ^ 2 = ‖x - Q.starProjection x‖ ^ 2 + ‖Q.starProjection x‖ ^ 2 := by
    have := norm_add_sq_real (x - Q.starProjection x) (Q.starProjection x)
    rw [sub_add_cancel, h0] at this
    linarith
  have h3 : ‖x - Q.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

private theorem inner_sub_starProjection {n ℓ : ℕ}
    (p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ))
    (hp : ∀ x, ∃ T : Submodule ℝ (Amb n ℓ), p x = T.starProjection)
    (x : Amb n ℓ) : inner ℝ x (x - p x x) = ‖x - p x x‖ ^ 2 := by
  obtain ⟨Q, hQ⟩ := hp x
  rw [hQ]
  have h0 : inner ℝ (x - Q.starProjection x) (Q.starProjection x) = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
  calc inner ℝ x (x - Q.starProjection x) =
        inner ℝ ((x - Q.starProjection x) + Q.starProjection x) (x - Q.starProjection x) := by
        rw [sub_add_cancel]
    _ = ‖x - Q.starProjection x‖ ^ 2 := by
        rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, h0, add_zero]

private theorem weight_singleton_eq_zero_of_isVarifoldOf {n ℓ : ℕ}
    {U : Set (Amb n ℓ)} {M : Set (Amb n ℓ)} {θ : Amb n ℓ → ℝ}
    {V : Varifold n U} (hV : V.isVarifoldOf M θ) (hn : 1 ≤ n) (p : Amb n ℓ) :
    V.weight {p} = 0 := by
  have hH0 : (μHE[n] : Measure (Amb n ℓ)) {p} = 0 := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
    have hnull := MeasureTheory.Measure.nullSingletonClass_hausdorff (X := Amb n ℓ)
      (d := (n : ℝ)) (Nat.cast_pos.2 (by omega))
    rw [hnull.measure_singleton p, smul_zero]
  rw [hV.weight_eq, withDensity_apply _ (measurableSet_singleton p)]
  apply setLIntegral_measure_zero
  rw [Measure.restrict_apply (measurableSet_singleton p)]
  exact measure_mono_null inter_subset_left hH0

private theorem aestronglyMeasurable_comp_smul {n ℓ : ℕ}
    (μ : Measure (Amb n ℓ)) (f : Amb n ℓ → ℝ) (c : ℝ) (hf : Continuous f) :
    AEStronglyMeasurable (fun x : Amb n ℓ => f (c • x)) μ := by
  have hc : Continuous (fun x : Amb n ℓ => c • x) := continuous_id.const_smul c
  exact (hf.comp hc).aestronglyMeasurable

private theorem tendsto_gk_smooth {n ℓ : ℕ}
    (χk : ℕ → ℝ → ℝ) (gk : ℕ → Amb n ℓ → ℝ) (G : Amb n ℓ → ℝ)
    (ξ : Amb n ℓ) (ρ d τ : ℝ)
    (hgk : gk = fun j y => χk j ‖y‖ *
      Real.smoothTransition (((1 + d) * ρ - ‖y - ξ‖) / (d * ρ)))
    (hG : G = fun x => (if 1 / 2 < ‖τ⁻¹ • x‖ ∧ ‖τ⁻¹ • x‖ < ‖ξ‖ + ρ then 1 else 0) *
      Real.smoothTransition (((1 + d) * ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ)))
    (hχ : ∀ u : ℝ, Tendsto (fun j : ℕ => χk j u) atTop
      (𝓝 (if 1 / 2 < u ∧ u < ‖ξ‖ + ρ then 1 else 0))) :
    ∀ x : Amb n ℓ, Tendsto (fun j : ℕ => gk j (τ⁻¹ • x)) atTop (𝓝 (G x)) := by
  intro x
  rw [hgk, hG]
  exact (hχ ‖τ⁻¹ • x‖).mul_const _

private theorem integrable_indicator_one_amb {n ℓ : ℕ}
    (μ : Measure (Amb n ℓ)) {s : Set (Amb n ℓ)} (hs : MeasurableSet s)
    (hμ : μ s < ∞) : Integrable (s.indicator (1 : Amb n ℓ → ℝ)) μ :=
  (integrable_indicator_iff hs).2 (integrableOn_const hμ.ne)

private theorem norm_gk_le_indicator_amb {n ℓ : ℕ}
    (χk : ℕ → ℝ → ℝ) (gk : ℕ → Amb n ℓ → ℝ)
    (ξ : Amb n ℓ) (ρ d τ : ℝ)
    (hgk : gk = fun j y => χk j ‖y‖ *
      Real.smoothTransition (((1 + d) * ρ - ‖y - ξ‖) / (d * ρ)))
    (hχb : ∀ (j : ℕ) (u : ℝ), 0 ≤ χk j u ∧ χk j u ≤ 1)
    (hχsupp : ∀ (j : ℕ) (u : ℝ), χk j u ≠ 0 → u < ‖ξ‖ + ρ)
    (hφb : ∀ t : ℝ, 0 ≤ Real.smoothTransition (((1 + d) * ρ - t) / (d * ρ)) ∧
      Real.smoothTransition (((1 + d) * ρ - t) / (d * ρ)) ≤ 1)
    (hb1 : ‖ξ‖ + ρ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∀ (j : ℕ) (x : Amb n ℓ), ‖gk j (τ⁻¹ • x)‖ ≤
      (closedBall (0 : Amb n ℓ) 1).indicator 1 x := by
  intro j x
  rw [hgk]
  simp only
  by_cases hx : χk j ‖τ⁻¹ • x‖ *
      Real.smoothTransition (((1 + d) * ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ)) = 0
  · rw [hx, norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  · have h1 := hχsupp j _ (left_ne_zero_of_mul hx)
    have hmem : x ∈ closedBall (0 : Amb n ℓ) 1 := by
      rw [mem_closedBall, dist_zero_right]
      have h2 := h1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ0.le)] at h2
      have h3 : τ⁻¹ * ‖x‖ < 1 := lt_of_lt_of_le h2 hb1
      rw [inv_mul_lt_iff₀ hτ0, mul_one] at h3
      linarith only [h3, hτ1]
    have hχn := hχb j ‖τ⁻¹ • x‖
    have hφn := hφb ‖τ⁻¹ • x - ξ‖
    rw [indicator_of_mem hmem, Pi.one_apply, Real.norm_of_nonneg (mul_nonneg hχn.1 hφn.1)]
    exact mul_le_one_of_nonneg hχn.2 hφn.1 hφn.2

private theorem tendsto_integral_dominated_amb {n ℓ : ℕ}
    (μ : Measure (Amb n ℓ)) (F : ℕ → Amb n ℓ → ℝ) (G : Amb n ℓ → ℝ)
    (bound : Amb n ℓ → ℝ)
    (hFm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hbound_int : Integrable bound μ)
    (hbound : ∀ j, ∀ᵐ x ∂μ, ‖F j x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ => F j x) atTop (𝓝 (G x))) :
    Tendsto (fun j : ℕ => ∫ x, F j x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) :=
  tendsto_integral_of_dominated_convergence bound hFm hbound_int hbound hlim

private theorem le_of_tendsto_of_forall_le {u : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (h : ∀ j, u j ≤ b) : a ≤ b :=
  le_of_tendsto' hu h

private theorem conicalGle {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (gk : ℕ → Amb n ℓ → ℝ) (G : Amb n ℓ → ℝ)
    (τ C d L ρ : ℝ) (ξ : Amb n ℓ)
    (hlimGmul : Tendsto (fun j : ℕ => (τ ^ n)⁻¹ * ∫ x, gk j (τ⁻¹ • x) ∂V.weight)
      atTop (𝓝 ((τ ^ n)⁻¹ * ∫ x, G x ∂V.weight)))
    (hP4b' : ∀ j : ℕ, (τ ^ n)⁻¹ * ∫ x, gk j (τ⁻¹ • x) ∂V.weight ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L) :
    (τ ^ n)⁻¹ * ∫ x, G x ∂V.weight ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L :=
  le_of_tendsto' hlimGmul hP4b'

private theorem eq_smul_of_norm_eq_add {n ℓ : ℕ} {ξ y : Amb n ℓ} {ρ : ℝ}
    (hξ0 : 0 < ‖ξ‖) (hy1 : ‖y - ξ‖ ≤ ρ) (hy2 : ‖y‖ = ‖ξ‖ + ρ) :
    y = (1 + ρ / ‖ξ‖) • ξ := by
  let w : Amb n ℓ := y - ξ
  have hyw : y = ξ + w := by simp [w]
  have hw1 : ‖w‖ = ρ := by
    have h : ‖ξ + w‖ ≤ ‖ξ‖ + ‖w‖ := norm_add_le ξ w
    rw [← hyw, hy2] at h
    linarith
  have hsq : ‖ξ + w‖ ^ 2 = (‖ξ‖ + ‖w‖) ^ 2 := by rw [← hyw, hy2, hw1]
  have hinner : inner ℝ ξ w = ‖ξ‖ * ‖w‖ := by
    rw [norm_add_sq_real] at hsq
    linear_combination hsq / 2
  have h2 := inner_eq_norm_mul_iff_real.1 hinner
  rw [hw1] at h2
  have hw' : w = (ρ / ‖ξ‖) • ξ := by
    have h3 : (‖ξ‖)⁻¹ • (‖ξ‖ • w) = (‖ξ‖)⁻¹ • (ρ • ξ) := by rw [h2]
    rw [smul_smul, inv_mul_cancel₀ hξ0.ne', one_smul, smul_smul] at h3
    rw [h3, div_eq_inv_mul]
  rw [hyw, hw', add_smul, one_smul]

private theorem aestronglyMeasurable_of_tendsto_ae_amb {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ) (G : α → ℝ)
    (hF : ∀ j, AEStronglyMeasurable (F j) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ => F j x) atTop (𝓝 (G x))) :
    AEStronglyMeasurable G μ :=
  aestronglyMeasurable_of_tendsto_ae atTop hF hlim

private theorem integrable_of_tendsto_norm_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ) (G : α → ℝ) (bound : α → ℝ)
    (hFint : Integrable bound μ) (hGm : AEStronglyMeasurable G μ)
    (hlim : ∀ x, Tendsto (fun j : ℕ => F j x) atTop (𝓝 (G x)))
    (hbound : ∀ (j : ℕ) (x : α), ‖F j x‖ ≤ bound x) :
    Integrable G μ := by
  refine hFint.mono' hGm (Eventually.of_forall fun x => ?_)
  exact le_of_tendsto' ((hlim x).norm) (fun j => hbound j x)

private theorem conicalG_lower_bound {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    {V : Varifold n U} (G : Amb n ℓ → ℝ) (d ρ τ : ℝ) (ξ : Amb n ℓ)
    (hGint : Integrable G V.weight)
    (hweight : ∀ p : Amb n ℓ, V.weight {p} = 0)
    (hτB1 : closedBall (τ • ξ) (τ * ρ) ⊆ closedBall (0 : Amb n ℓ) 1)
    (hind_le_int : ∀ (f : Amb n ℓ → ℝ) (S : Set (Amb n ℓ)), MeasurableSet S →
      S ⊆ closedBall (0 : Amb n ℓ) 1 → Integrable f V.weight →
      (∀ x, S.indicator 1 x ≤ f x) → (V.weight S).toReal ≤ ∫ x, f x ∂V.weight)
    (hnorm_lo : ∀ y : Amb n ℓ, ‖ξ‖ - ‖y - ξ‖ ≤ ‖y‖)
    (hnorm_hi : ∀ y : Amb n ℓ, ‖y‖ ≤ ‖ξ‖ + ‖y - ξ‖)
    (hstrict : ∀ y : Amb n ℓ, ‖y - ξ‖ ≤ ρ → ‖y‖ = ‖ξ‖ + ρ →
      y = (1 + ρ / ‖ξ‖) • ξ)
    (hhalf : 1 / 2 < ‖ξ‖ - ρ)
    (hGdef : G = fun x => (if 1 / 2 < ‖τ⁻¹ • x‖ ∧ ‖τ⁻¹ • x‖ < ‖ξ‖ + ρ then 1 else 0) *
      Real.smoothTransition (((1 + d) * ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ)))
    (hφb : ∀ t : ℝ, 0 ≤ Real.smoothTransition (((1 + d) * ρ - t) / (d * ρ)) ∧
      Real.smoothTransition (((1 + d) * ρ - t) / (d * ρ)) ≤ 1)
    (hφ1 : ∀ t : ℝ, t ≤ ρ →
      Real.smoothTransition (((1 + d) * ρ - t) / (d * ρ)) = 1)
    (hτ0 : 0 < τ) :
    (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤ ∫ x, G x ∂V.weight := by
  obtain ⟨p, hpdef⟩ : ∃ p : Amb n ℓ, p = τ • ((1 + ρ / ‖ξ‖) • ξ) := ⟨_, rfl⟩
  have hsplit : V.weight (closedBall (τ • ξ) (τ * ρ) \ {p}) =
      V.weight (closedBall (τ • ξ) (τ * ρ)) := measure_sdiff_null (hweight p)
  rw [← hsplit]
  apply hind_le_int _ _ (measurableSet_closedBall.diff (measurableSet_singleton p))
    (sdiff_subset.trans hτB1) hGint
  intro x
  by_cases hx : x ∈ closedBall (τ • ξ) (τ * ρ) \ {p}
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hx1 := hx.1
    have hx2 := hx.2
    have hyξ : ‖τ⁻¹ • x - ξ‖ ≤ ρ := by
      rw [mem_closedBall, dist_eq_norm] at hx1
      have he : x - τ • ξ = τ • (τ⁻¹ • x - ξ) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul]
      rw [he, norm_smul, Real.norm_of_nonneg hτ0.le] at hx1
      exact le_of_mul_le_mul_left hx1 hτ0
    have hylo : 1 / 2 < ‖τ⁻¹ • x‖ := by linarith [hnorm_lo (τ⁻¹ • x)]
    have hyhi : ‖τ⁻¹ • x‖ < ‖ξ‖ + ρ := by
      rcases lt_or_eq_of_le (show ‖τ⁻¹ • x‖ ≤ ‖ξ‖ + ρ by linarith [hnorm_hi (τ⁻¹ • x)])
        with h | h
      · exact h
      · exfalso
        apply hx2
        have h' := hstrict _ hyξ h
        rw [mem_singleton_iff, hpdef, ← h', smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul]
    have hφ1' : Real.smoothTransition (((1 + d) * ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ)) = 1 :=
      hφ1 _ (by
        have e : (1 + d) * ρ - d * ρ = ρ := by ring
        linarith)
    rw [hGdef]
    simp only
    rw [ite_eq_left ⟨hylo, hyhi⟩, hφ1', one_mul]
  · rw [indicator_of_notMem hx, hGdef]
    simp only
    exact mul_nonneg (by split_ifs <;> norm_num) (hφb _).1

private theorem integrable_of_tendsto_norm_le_amb {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ) (G : α → ℝ) (bound : α → ℝ)
    (hFm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hFint : Integrable bound μ)
    (hlim : ∀ x, Tendsto (fun j : ℕ => F j x) atTop (𝓝 (G x)))
    (hbound : ∀ (j : ℕ) (x : α), ‖F j x‖ ≤ bound x) :
    Integrable G μ := by
  have hGm : AEStronglyMeasurable G μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hFm (Eventually.of_forall hlim)
  refine hFint.mono' hGm (Eventually.of_forall fun x => ?_)
  exact le_of_tendsto' ((hlim x).norm) (fun j => hbound j x)

private theorem conicalP4b_rewrite {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (χk : ℕ → ℝ → ℝ) (gk : ℕ → Amb n ℓ → ℝ)
    (ξ : Amb n ℓ) (ρ d τ C L : ℝ)
    (hP4b : ∀ j : ℕ, (τ ^ n)⁻¹ * ∫ x, χk j ‖τ⁻¹ • x‖ *
      Real.smoothTransition (((1 + d) * ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ)) ∂V.weight ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L)
    (hgk : gk = fun j y => χk j ‖y‖ *
      Real.smoothTransition (((1 + d) * ρ - ‖y - ξ‖) / (d * ρ))) :
    ∀ j : ℕ, (τ ^ n)⁻¹ * ∫ x, gk j (τ⁻¹ • x) ∂V.weight ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L := by
  intro j
  rw [hgk]
  exact hP4b j

private theorem tendsto_const_mul_amb {u : ℕ → ℝ} {a c : ℝ}
    (h : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun j : ℕ => c * u j) atTop (𝓝 (c * a)) :=
  h.const_mul c

private theorem conicalSecondBound {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (G : Amb n ℓ → ℝ) (gk : ℕ → Amb n ℓ → ℝ)
    (τ C d L ρ : ℝ) (ξ : Amb n ℓ) (hτ0 : 0 < τ)
    (hGlow : (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤ ∫ x, G x ∂V.weight)
    (hlimG : Tendsto (fun j : ℕ => ∫ x, gk j (τ⁻¹ • x) ∂V.weight) atTop
      (𝓝 (∫ x, G x ∂V.weight)))
    (hP4b' : ∀ j : ℕ, (τ ^ n)⁻¹ * ∫ x, gk j (τ⁻¹ • x) ∂V.weight ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L) :
    (τ ^ n)⁻¹ * (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L :=
  (mul_le_mul_of_nonneg_left hGlow (inv_nonneg.2 (pow_nonneg hτ0.le n))).trans
    (le_of_tendsto_of_forall_le
      (tendsto_const_mul_amb (u := fun j : ℕ => ∫ x, gk j (τ⁻¹ • x) ∂V.weight)
        (a := ∫ x, G x ∂V.weight) (c := (τ ^ n)⁻¹) hlimG) hP4b')

private theorem conicalConvertSecond {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (S2 S3 : Set (Amb n ℓ)) (c e : ℝ)
    (h2 : V.weight S2 < ⊤)
    (h3 : V.weight (S3 ∩ closedBall (0 : Amb n ℓ) 1) < ⊤)
    (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : c * (V.weight S2).toReal ≤
      (V.weight (S3 ∩ closedBall (0 : Amb n ℓ) 1)).toReal + e) :
    ENNReal.ofReal c * V.weight S2 ≤ V.weight S3 + ENNReal.ofReal e := by
  calc ENNReal.ofReal c * V.weight S2 = ENNReal.ofReal (c * (V.weight S2).toReal) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal h2.ne]
    _ ≤ ENNReal.ofReal ((V.weight (S3 ∩ closedBall (0 : Amb n ℓ) 1)).toReal + e) :=
        ENNReal.ofReal_le_ofReal h
    _ = V.weight (S3 ∩ closedBall (0 : Amb n ℓ) 1) + ENNReal.ofReal e := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg he, ENNReal.ofReal_toReal h3.ne]
    _ ≤ V.weight S3 + ENNReal.ofReal e := add_le_add (measure_mono inter_subset_left) le_rfl

private theorem conicalConvertFirst {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (S1 S2 : Set (Amb n ℓ)) (c e : ℝ)
    (h1 : V.weight S1 < ⊤) (h2 : V.weight S2 < ⊤)
    (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : (V.weight S1).toReal ≤ c * (V.weight S2).toReal + e) :
    V.weight S1 ≤ ENNReal.ofReal c * V.weight S2 + ENNReal.ofReal e := by
  rw [← ENNReal.ofReal_toReal h1.ne, ← ENNReal.ofReal_toReal h2.ne,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (mul_nonneg hc ENNReal.toReal_nonneg) he]
  exact ENNReal.ofReal_le_ofReal h

private theorem conical_first_ball_subset {n ℓ : ℕ} {ξ : Amb n ℓ} {δ ρ θ : ℝ}
    (hξ : ‖ξ‖ = 1 - θ) (hθ : θ < 1 / 4) (hρ0 : 0 < ρ) (hρθ : ρ ≤ θ)
    (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    closedBall ξ ((1 - δ ^ (1 / 4 : ℝ)) * ρ) ⊆ closedBall (0 : Amb n ℓ) 1 := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [mem_closedBall, dist_zero_right]
  have hd0 : 0 < δ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hd1 : δ ^ (1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one hδ.le (by linarith) (by norm_num)
  have hr0 : 0 ≤ (1 - δ ^ (1 / 4 : ℝ)) * ρ :=
    mul_nonneg (by linarith) hρ0.le
  calc ‖y‖ = ‖ξ + (y - ξ)‖ := by rw [add_sub_cancel]
    _ ≤ ‖ξ‖ + ‖y - ξ‖ := norm_add_le _ _
    _ ≤ 1 - θ + (1 - δ ^ (1 / 4 : ℝ)) * ρ := by
        rw [hξ]
        gcongr
    _ ≤ 1 := by nlinarith [hρθ, hd0]

private theorem conical_second_ball_subset {n ℓ : ℕ} {ξ : Amb n ℓ} {θ ρ τ : ℝ}
    (hξ : ‖ξ‖ = 1 - θ) (hθ : θ < 1 / 4) (hρ0 : 0 < ρ) (hρθ : ρ ≤ θ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    closedBall (τ • ξ) (τ * ρ) ⊆ closedBall (0 : Amb n ℓ) 1 := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [mem_closedBall, dist_zero_right]
  calc ‖y‖ = ‖τ • ξ + (y - τ • ξ)‖ := by rw [add_sub_cancel]
    _ ≤ ‖τ • ξ‖ + ‖y - τ • ξ‖ := norm_add_le _ _
    _ ≤ τ * (1 - θ) + τ * ρ := by
        rw [norm_smul, Real.norm_of_nonneg hτ0.le, hξ]
        gcongr
    _ ≤ 1 := by
        have he : τ * (1 - θ) + τ * ρ = τ * (1 - θ + ρ) := by ring
        rw [he]
        have hle : 1 - θ + ρ ≤ 1 := by linarith only [hρθ]
        exact mul_le_one_of_nonneg hτ1 (by linarith [hθ, hρ0]) hle

private structure ConicalSecondTail {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (C d L ρ τ : ℝ) (ξ : Amb n ℓ) where
  G : Amb n ℓ → ℝ
  gk : ℕ → Amb n ℓ → ℝ

private theorem ConicalSecondTail.second {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    {V : Varifold n U} {C d L ρ τ : ℝ} {ξ : Amb n ℓ}
    (D : ConicalSecondTail V C d L ρ τ ξ)
    (hτ0 : 0 < τ)
    (hGlow : (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤ ∫ x, D.G x ∂V.weight)
    (hlimG : Tendsto (fun j : ℕ => ∫ x, D.gk j (τ⁻¹ • x) ∂V.weight) atTop
      (𝓝 (∫ x, D.G x ∂V.weight)))
    (hP4b : ∀ j : ℕ, (τ ^ n)⁻¹ * ∫ x, D.gk j (τ⁻¹ • x) ∂V.weight ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L) :
    (τ ^ n)⁻¹ * (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L :=
  @conicalSecondBound n ℓ U V D.G D.gk τ C d L ρ ξ hτ0 hGlow hlimG hP4b

private theorem conical_add_of_sub_le {T U B K C : ℝ}
    (h : T - U ≤ K) (hK : K ≤ C) (hU : U ≤ B) : T ≤ B + C := by
  linarith

private theorem conicalSecondInequality {n ℓ : ℕ} (hn : 1 ≤ n)
    {U : Set (Amb n ℓ)} (V : Varifold n U)
    (p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ))
    (H : Amb n ℓ → Amb n ℓ)
    (hLoc : LocallyIntegrableOn H U V.weight)
    (hdiv : HasTangentDivergence V p H)
    (hT1 : AEStronglyMeasurable p V.weight)
    (hT2 : ∀ᵐ x ∂V.weight, ∃ P : Submodule ℝ (Amb n ℓ),
      Module.finrank ℝ P = n ∧ p x = P.starProjection)
    (hPx : ∀ x, ‖x - p x x‖ ≤ ‖x‖)
    (hPi : ∀ x, inner ℝ x (x - p x x) = ‖x - p x x‖ ^ 2)
    (hB1 : closedBall (0 : Amb n ℓ) 1 ⊆ U)
    (hweight : ∀ q : Amb n ℓ, V.weight {q} = 0)
    (hμ1 : V.weight (closedBall (0 : Amb n ℓ) 1) < ⊤)
    (hμsub : ∀ S : Set (Amb n ℓ), S ⊆ closedBall (0 : Amb n ℓ) 1 → V.weight S < ⊤)
    (lam : ℝ) (ξ : Amb n ℓ) (hξ0 : 0 < ‖ξ‖)
    (ρ τ d L C KS ω κ ε Λ : ℝ)
    (hlam : 0 < lam) (hlamτ2 : lam ≤ τ * (1 / 2))
    (hb1 : ‖ξ‖ + ρ ≤ 1) (hhalf : 1 / 2 < ‖ξ‖ - ρ)
    (hρ0 : 0 < ρ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hd1 : d < 1) (hε0 : 0 < ε)
    (hτB1 : closedBall (τ • ξ) (τ * ρ) ⊆ closedBall (0 : Amb n ℓ) 1)
    (hprof : ∀ c : ℝ,
        ContDiff ℝ 1 (fun t => Real.smoothTransition ((c - t) / (d * ρ))) ∧
        (∀ t, 0 ≤ Real.smoothTransition ((c - t) / (d * ρ)) ∧
          Real.smoothTransition ((c - t) / (d * ρ)) ≤ 1) ∧
        (∀ t, t ≤ c - d * ρ → Real.smoothTransition ((c - t) / (d * ρ)) = 1) ∧
        (∀ t, c ≤ t → Real.smoothTransition ((c - t) / (d * ρ)) = 0) ∧
        (∀ t, |deriv (fun t => Real.smoothTransition ((c - t) / (d * ρ))) t| ≤ κ / ρ))
    (hprofcd : ∀ c : ℝ, 0 < c - d * ρ →
        ContDiff ℝ 1 (fun y : Amb n ℓ => Real.smoothTransition ((c - ‖y - ξ‖) / (d * ρ))))
    (hEb :
      (2 + 2 * κ * ε) *
          (∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
            ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ∂V.weight) +
        2 * κ / ε *
          (∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
            (‖x‖ ^ n)⁻¹ ∂V.weight) +
        4 * ρ *
          (∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
            (‖x‖ ^ (n - 1))⁻¹ * ‖H x‖ ∂V.weight) ≤
        (2 * (ω + 3) * (1 + KS) + 2 * KS * (Λ + 3) * (n + 1) + 4 * n) * d * L)
    (hEC : (2 * (ω + 3) * (1 + KS) + 2 * KS * (Λ + 3) * (n + 1) + 4 * n) * d * L ≤
      C * d * L) :
    (τ ^ n)⁻¹ * (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall (0 : Amb n ℓ) 1)).toReal +
        C * d * L := by
  have hk : ∀ j : ℕ, (0 : ℝ) < (j : ℝ) + 1 := fun j => by positivity
  obtain ⟨χk, hχkdef⟩ : ∃ χk : ℕ → ℝ → ℝ, χk = fun (j : ℕ) (u : ℝ) =>
      Real.smoothTransition (((j : ℝ) + 1) * (u - 1 / 2)) *
        Real.smoothTransition (((j : ℝ) + 1) * (‖ξ‖ + ρ - u)) := ⟨_, rfl⟩
  have hf1cd : ∀ j : ℕ, ContDiff ℝ 1 (fun u : ℝ => Real.smoothTransition (((j : ℝ) + 1) * (u - 1 / 2))) :=
    fun j => Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hf2cd : ∀ j : ℕ, ContDiff ℝ 1 (fun u : ℝ => Real.smoothTransition (((j : ℝ) + 1) * (‖ξ‖ + ρ - u))) :=
    fun j => Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hχcd : ∀ j, ContDiff ℝ 1 (χk j) := by
    intro j
    rw [hχkdef]
    exact (hf1cd j).mul (hf2cd j)
  have hχb : ∀ j u, 0 ≤ χk j u ∧ χk j u ≤ 1 := by
    intro j u
    rw [hχkdef]
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one_of_nonneg (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ0 : ∀ j u, u ≤ 1 / 2 → χk j u = 0 := by
    intro j u hu
    have h0 : ((j : ℝ) + 1) * (u - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hk j).le (by linarith)
    rw [hχkdef]
    simp only
    rw [Real.smoothTransition.zero_of_nonpos h0, zero_mul]
  have hχsupp : ∀ j u, χk j u ≠ 0 → 1 / 2 < u ∧ u < ‖ξ‖ + ρ := by
    intro j u h
    constructor
    · by_contra hu
      push Not at hu
      exact h (hχ0 j u hu)
    · by_contra hu
      push Not at hu
      apply h
      have h0 : ((j : ℝ) + 1) * (‖ξ‖ + ρ - u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hk j).le (by linarith)
      rw [hχkdef]
      simp only
      rw [Real.smoothTransition.zero_of_nonpos h0, mul_zero]
  have hχlim : ∀ u, Tendsto (fun j => χk j u) atTop
      (𝓝 (if 1 / 2 < u ∧ u < ‖ξ‖ + ρ then 1 else 0)) := by
    intro u
    split_ifs with hu
    · apply tendsto_const_nhds.congr'
      have hu1 : 0 < u - 1 / 2 := by linarith [hu.1]
      have hu2 : 0 < ‖ξ‖ + ρ - u := by linarith [hu.2]
      obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / (u - 1 / 2)) (1 / (‖ξ‖ + ρ - u)))
      filter_upwards [eventually_ge_atTop N] with j hj
      have hj' : (N : ℝ) ≤ j := Nat.cast_le.2 hj
      have h1 : 1 ≤ ((j : ℝ) + 1) * (u - 1 / 2) := by
        have : 1 / (u - 1 / 2) < (j : ℝ) + 1 :=
          lt_of_le_of_lt (le_max_left _ _) (by linarith)
        rw [div_lt_iff₀ hu1] at this
        linarith
      have h2 : 1 ≤ ((j : ℝ) + 1) * (‖ξ‖ + ρ - u) := by
        have : 1 / (‖ξ‖ + ρ - u) < (j : ℝ) + 1 :=
          lt_of_le_of_lt (le_max_right _ _) (by linarith)
        rw [div_lt_iff₀ hu2] at this
        linarith
      rw [hχkdef]
      simp only
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
        mul_one]
    · apply tendsto_const_nhds.congr
      intro j
      by_contra h
      exact hu (hχsupp j u (Ne.symm h))
  have hχTV : ∀ j α β, α ≤ β → ∫ u in α..β, |deriv (χk j) u| ≤ 2 := by
    intro j α β hαβ
    obtain ⟨f₁, hf₁⟩ : ∃ f : ℝ → ℝ, f = fun u => Real.smoothTransition (((j : ℝ) + 1) * (u - 1 / 2)) :=
      ⟨_, rfl⟩
    obtain ⟨f₂, hf₂⟩ : ∃ f : ℝ → ℝ, f = fun u => Real.smoothTransition (((j : ℝ) + 1) * (‖ξ‖ + ρ - u)) :=
      ⟨_, rfl⟩
    have hc₁ : ContDiff ℝ 1 f₁ := by rw [hf₁]; exact hf1cd j
    have hc₂ : ContDiff ℝ 1 f₂ := by rw [hf₂]; exact hf2cd j
    have hm₁ : Monotone f₁ := by
      rw [hf₁]
      intro u v huv
      exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith) (hk j).le)
    have ha₂ : Antitone f₂ := by
      rw [hf₂]
      intro u v huv
      exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith) (hk j).le)
    have hb₁ : ∀ u, 0 ≤ f₁ u ∧ f₁ u ≤ 1 := fun u => by
      rw [hf₁]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hb₂ : ∀ u, 0 ≤ f₂ u ∧ f₂ u ≤ 1 := fun u => by
      rw [hf₂]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hχeq : χk j = fun u => f₁ u * f₂ u := by rw [hχkdef, hf₁, hf₂]
    have hderiv : ∀ u, deriv (χk j) u = deriv f₁ u * f₂ u + f₁ u * deriv f₂ u := by
      intro u
      rw [hχeq]
      exact deriv_mul (hc₁.differentiable one_ne_zero u) (hc₂.differentiable one_ne_zero u)
    have hbound : ∀ u, |deriv (χk j) u| ≤ deriv f₁ u - deriv f₂ u := by
      intro u
      rw [hderiv u]
      have h1 : 0 ≤ deriv f₁ u := hm₁.deriv_nonneg
      have h2 : deriv f₂ u ≤ 0 := ha₂.deriv_nonpos
      have p1 : deriv f₁ u * f₂ u ≤ deriv f₁ u := mul_le_of_le_one_right h1 (hb₂ u).2
      have p2 : 0 ≤ deriv f₁ u * f₂ u := mul_nonneg h1 (hb₂ u).1
      have p3 : f₁ u * deriv f₂ u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hb₁ u).1 h2
      have p4 : deriv f₂ u ≤ f₁ u * deriv f₂ u := le_mul_of_le_one_left h2 (hb₁ u).2
      rw [abs_le]
      constructor <;> linarith
    have hd₁ : Continuous (deriv f₁) := hc₁.continuous_deriv le_rfl
    have hd₂ : Continuous (deriv f₂) := hc₂.continuous_deriv le_rfl
    calc ∫ u in α..β, |deriv (χk j) u| ≤ ∫ u in α..β, (deriv f₁ u - deriv f₂ u) :=
          intervalIntegral.integral_mono_on hαβ
            (((hχcd j).continuous_deriv le_rfl).abs.intervalIntegrable _ _)
            ((hd₁.sub hd₂).intervalIntegrable _ _) (fun u _ => hbound u)
      _ = (f₁ β - f₁ α) - (f₂ β - f₂ α) := by
          rw [intervalIntegral.integral_sub (hd₁.intervalIntegrable _ _)
            (hd₂.intervalIntegrable _ _),
            intervalIntegral.integral_deriv_eq_sub
              (fun u _ => hc₁.differentiable one_ne_zero u) (hd₁.intervalIntegrable _ _),
            intervalIntegral.integral_deriv_eq_sub
              (fun u _ => hc₂.differentiable one_ne_zero u) (hd₂.intervalIntegrable _ _)]
      _ ≤ 2 := by linarith [hb₁ α, hb₁ β, hb₂ α, hb₂ β]
  have hφ2cd := hprofcd ((1 + d) * ρ) (by
    have e : (1 + d) * ρ - d * ρ = ρ := by ring
    rw [e]; exact hρ0)
  have hgkcd : ∀ j, ContDiff ℝ 1 (fun y : Amb n ℓ => χk j ‖y‖ *
      Real.smoothTransition (((1 + d) * ρ - ‖y - ξ‖) / (d * ρ))) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < 1 / 2
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      rw [hχ0 j _ (le_of_lt hz), zero_mul]
    · have hy0 : y ≠ 0 := by
        intro h
        rw [h, norm_zero] at hy
        norm_num at hy
      exact ((hχcd j).contDiffAt.comp y (contDiffAt_norm ℝ hy0)).mul hφ2cd.contDiffAt
  have hint_le_ind : ∀ (f : Amb n ℓ → ℝ) (S : Set (Amb n ℓ)), MeasurableSet S →
      S ⊆ closedBall 0 1 → Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ S.indicator 1 x) →
      ∫ x, f x ∂V.weight ≤ (V.weight S).toReal := by
    intro f S hS hS1 hf hf0 hfS
    have hint : Integrable (S.indicator (1 : Amb n ℓ → ℝ)) V.weight := by
      rw [integrable_indicator_iff hS]
      exact integrableOn_const (hμsub S hS1).ne
    have hfint : Integrable f V.weight := hint.mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hf0 x)]; exact hfS x)
    calc ∫ x, f x ∂V.weight ≤ ∫ x, S.indicator 1 x ∂V.weight :=
          integral_mono hfint hint hfS
      _ = (V.weight S).toReal := by rw [integral_indicator_one hS, measureReal_def]
  have hind_le_int : ∀ (f : Amb n ℓ → ℝ) (S : Set (Amb n ℓ)), MeasurableSet S →
      S ⊆ closedBall 0 1 → Integrable f V.weight → (∀ x, S.indicator 1 x ≤ f x) →
      (V.weight S).toReal ≤ ∫ x, f x ∂V.weight := by
    intro f S hS hS1 hfint hfS
    have hint : Integrable (S.indicator (1 : Amb n ℓ → ℝ)) V.weight := by
      rw [integrable_indicator_iff hS]
      exact integrableOn_const (hμsub S hS1).ne
    calc (V.weight S).toReal = ∫ x, S.indicator 1 x ∂V.weight := by
          rw [integral_indicator_one hS, measureReal_def]
      _ ≤ ∫ x, f x ∂V.weight := integral_mono hint hfint hfS
  have hP4b : ∀ j : ℕ, (τ ^ n)⁻¹ * ∫ x, χk j ‖τ⁻¹ • x‖ *
      Real.smoothTransition (((1 + d) * ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ)) ∂V.weight ≤
      (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal + C * d * L := by
    intro j
    have h := conicalTestFunctionEstimate hn V p H hLoc hdiv hT1 hT2 hPx hPi hB1 lam (1 / 2) (‖ξ‖ + ρ) τ ρ κ ε ξ hlam
      hlamτ2 hb1 hτ0 hτ1 hρ0 hε0 (χk j)
      (fun t => Real.smoothTransition (((1 + d) * ρ - t) / (d * ρ)))
      (hχcd j) (hprof _).1 (hχb j) (hprof _).2.1 (hχTV j) (hprof _).2.2.2.2
      (fun t ht => (hprof _).2.2.2.1 t (by
        have : (1 + d) * ρ ≤ 2 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0.le
        linarith)) (hgkcd j)
      (fun y hy => hχsupp j _ (left_ne_zero_of_mul hy))
    have hgk_le : ∫ x, χk j ‖x‖ * Real.smoothTransition (((1 + d) * ρ - ‖x - ξ‖) / (d * ρ))
        ∂V.weight ≤ (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal := by
      apply hint_le_ind _ _ (measurableSet_closedBall.inter measurableSet_closedBall)
        inter_subset_right (hgkcd j).continuous
        (fun x => mul_nonneg (hχb j _).1 ((hprof _).2.1 _).1)
      intro x
      by_cases hx : χk j ‖x‖ * Real.smoothTransition (((1 + d) * ρ - ‖x - ξ‖) / (d * ρ)) = 0
      · rw [hx]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
      · have h1 := hχsupp j _ (left_ne_zero_of_mul hx)
        have h2 : ‖x - ξ‖ < (1 + d) * ρ := by
          by_contra hh
          push Not at hh
          exact hx (by rw [(hprof _).2.2.2.1 _ hh, mul_zero])
        have hmem : x ∈ closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1 :=
          ⟨by rw [mem_closedBall, dist_eq_norm]; exact h2.le,
            by rw [mem_closedBall, dist_zero_right]; linarith [h1.2]⟩
        rw [indicator_of_mem hmem, Pi.one_apply]
        exact mul_le_one_of_nonneg (hχb j _).2 ((hprof _).2.1 _).1 ((hprof _).2.1 _).2
    rw [abs_le] at h
    exact conical_add_of_sub_le h.2 (hEb.trans hEC) hgk_le
  let G : Amb n ℓ → ℝ := fun x =>
      (if 1 / 2 < ‖τ⁻¹ • x‖ ∧ ‖τ⁻¹ • x‖ < ‖ξ‖ + ρ then 1 else 0) *
        Real.smoothTransition (((1 + d) * ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ))
  have hGdef : G = fun x =>
      (if 1 / 2 < ‖τ⁻¹ • x‖ ∧ ‖τ⁻¹ • x‖ < ‖ξ‖ + ρ then 1 else 0) *
        Real.smoothTransition (((1 + d) * ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ)) := rfl
  let gk : ℕ → Amb n ℓ → ℝ := fun j y =>
      χk j ‖y‖ * Real.smoothTransition (((1 + d) * ρ - ‖y - ξ‖) / (d * ρ))
  have hgkdef : gk = fun j y =>
      χk j ‖y‖ * Real.smoothTransition (((1 + d) * ρ - ‖y - ξ‖) / (d * ρ)) := rfl
  have hgkc : ∀ j, Continuous (gk j) := fun j => by rw [hgkdef]; exact (hgkcd j).continuous
  have hP4b' := conicalP4b_rewrite V χk gk ξ ρ d τ C L hP4b hgkdef
  have hgkm : ∀ j : ℕ, AEStronglyMeasurable (fun x : Amb n ℓ => gk j (τ⁻¹ • x)) V.weight :=
    fun j => aestronglyMeasurable_comp_smul V.weight (gk j) (τ⁻¹) (hgkc j)
  have hGlim : ∀ x, Tendsto (fun j : ℕ => gk j (τ⁻¹ • x)) atTop (𝓝 (G x)) :=
    tendsto_gk_smooth χk gk G ξ ρ d τ hgkdef hGdef hχlim
  have hB1int : Integrable ((closedBall (0 : Amb n ℓ) 1).indicator (1 : Amb n ℓ → ℝ))
      V.weight := integrable_indicator_one_amb V.weight measurableSet_closedBall hμ1
  have hgkb : ∀ j : ℕ, ∀ x : Amb n ℓ, ‖gk j (τ⁻¹ • x)‖ ≤
      (closedBall (0 : Amb n ℓ) 1).indicator 1 x :=
    norm_gk_le_indicator_amb (n := n) (ℓ := ℓ) (χk := χk) (gk := gk)
      (ξ := ξ) (ρ := ρ) (d := d) (τ := τ) (hgk := hgkdef)
      (hχb := hχb) (hχsupp := fun j u h => (hχsupp j u h).2)
      (hφb := fun t => (hprof ((1 + d) * ρ)).2.1 t)
      (hb1 := hb1) (hτ0 := hτ0) (hτ1 := hτ1)
  have hlimG : Tendsto (fun j : ℕ => ∫ x, gk j (τ⁻¹ • x) ∂V.weight) atTop
      (𝓝 (∫ x, G x ∂V.weight)) :=
    tendsto_integral_dominated_amb V.weight (fun j x => gk j (τ⁻¹ • x)) G
      ((closedBall (0 : Amb n ℓ) 1).indicator 1) hgkm hB1int
      (fun j => Eventually.of_forall (hgkb j)) (Eventually.of_forall hGlim)
  have hnorm_lo : ∀ y : Amb n ℓ, ‖ξ‖ - ‖y - ξ‖ ≤ ‖y‖ := by
    intro y
    have := norm_sub_norm_le ξ y
    rw [norm_sub_rev ξ y] at this
    linarith
  have hnorm_hi : ∀ y : Amb n ℓ, ‖y‖ ≤ ‖ξ‖ + ‖y - ξ‖ := by
    intro y
    calc ‖y‖ = ‖ξ + (y - ξ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ξ‖ + ‖y - ξ‖ := norm_add_le _ _
  have hstrict := fun y (hy1 : ‖y - ξ‖ ≤ ρ) (hy2 : ‖y‖ = ‖ξ‖ + ρ) =>
    eq_smul_of_norm_eq_add hξ0 hy1 hy2
  have hGm : AEStronglyMeasurable G V.weight :=
    aestronglyMeasurable_of_tendsto_ae _ hgkm (Eventually.of_forall hGlim)
  have hGint : Integrable G V.weight :=
    hB1int.mono' hGm (Eventually.of_forall fun x =>
      le_of_tendsto' ((hGlim x).norm) fun j => hgkb j x)
  have hGlow : (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤ ∫ x, G x ∂V.weight :=
    conicalG_lower_bound (n := n) (ℓ := ℓ) (U := U) G d ρ τ ξ hGint hweight hτB1
      hind_le_int hnorm_lo hnorm_hi hstrict hhalf hGdef
      (fun t => (hprof ((1 + d) * ρ)).2.1 t)
      (fun t ht => (hprof ((1 + d) * ρ)).2.2.1 t (by
        have e : (1 + d) * ρ - d * ρ = ρ := by ring
        linarith)) hτ0
  exact @ConicalSecondTail.second n ℓ U V C d L ρ τ ξ ⟨G, gk⟩ hτ0 hGlow hlimG hP4b'

private theorem conicalAssembly : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ Λ : ℝ, 0 < Λ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (lam θ δ : ℝ), 0 < lam → lam < 1 / 4 → 0 < θ → θ < 1 / 4 → 0 < δ → δ < 1 / 4 →
  ∀ ξ : Amb n ℓ, ‖ξ‖ = 1 - θ →
  ∀ (U : Set (Amb n ℓ)), IsOpen U → closedBall 0 1 ⊆ U →
  ∀ (V : Varifold n U) (p : Amb n ℓ → (Amb n ℓ →L[ℝ] Amb n ℓ))
    (H : Amb n ℓ → Amb n ℓ),
    AEStronglyMeasurable p V.weight →
    (∀ᵐ x ∂V.weight, ∃ T : Submodule ℝ (Amb n ℓ),
      Module.finrank ℝ T = n ∧ p x = T.starProjection) →
    (∀ x, ∃ T : Submodule ℝ (Amb n ℓ), p x = T.starProjection) →
    LocallyIntegrableOn H U V.weight → HasTangentDivergence V p H →
    (∀ p : Amb n ℓ, V.weight {p} = 0) →
    (∀ r ∈ Icc lam 1,
      |(V.weight (closedBall 0 1)).toReal / euclideanUnitBallVolume n -
          (V.weight (closedBall 0 lam)).toReal / (euclideanUnitBallVolume n * lam ^ n)| +
        r ^ (1 - (n : ℝ)) * ∫ x in closedBall (0 : Amb n ℓ) r, ‖H x‖ ∂V.weight ≤ δ) →
    V.weight (closedBall 0 1) ≤ ENNReal.ofReal Λ →
  ∀ ρ ∈ Ioc 0 θ, ∀ τ ∈ Icc (2 * lam) 1,
    (V.weight (closedBall ξ ((1 - δ ^ (1 / 4 : ℝ)) * ρ))).toReal ≤
        (τ ^ n)⁻¹ * (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal +
          C * δ ^ (1 / 4 : ℝ) * |Real.log lam| ∧
      (τ ^ n)⁻¹ * (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤
        (V.weight (closedBall ξ ((1 + δ ^ (1 / 4 : ℝ)) * ρ) ∩ closedBall (0 : Amb n ℓ) 1)).toReal +
          C * δ ^ (1 / 4 : ℝ) * |Real.log lam| := by
  intro n ℓ hn Λ hΛ
  obtain ⟨KS, hKS0, hKS⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K := by
    have hc : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (Real.norm_eq_abs _ ▸ hK t ht).trans (le_max_left _ _)
    · have hd : deriv Real.smoothTransition t = 0 := by
        rw [mem_Icc, not_and_or] at ht
        rcases ht with h | h
        · push Not at h
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with u hu
            exact Real.smoothTransition.zero_of_nonpos hu.le
          rw [hev.deriv_eq]
          simp
        · push Not at h
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h] with u hu
            exact Real.smoothTransition.one_of_one_le hu.le
          rw [hev.deriv_eq]
          simp
      rw [hd, abs_zero]
      exact le_max_right _ _
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = euclideanUnitBallVolume n := ⟨_, rfl⟩
  rw [← hωdef] at hω
  refine ⟨Λ + 3 + (2 * (ω + 3) * (1 + KS) + 2 * KS * (Λ + 3) * (n + 1) + 4 * n), by positivity, ?_⟩
  intro lam θ δ hlam hlam4 hθ hθ4 hδ hδ4 ξ hξ U hU hB1 V p H hT1 hT2 hp_proj hLoc hdiv hweight hhyp hΛV ρ hρ τ hτ
  rw [← hωdef] at hhyp
  obtain ⟨hρ0, hρθ⟩ := hρ
  obtain ⟨hτlam, hτ1⟩ := hτ
  have hlam1 : lam < 1 := by linarith
  have hτ0 : 0 < τ := by linarith
  have hlamτ : lam ≤ τ := by linarith
  have hPx : ∀ x, ‖x - p x x‖ ≤ ‖x‖ := norm_sub_starProjection_le p hp_proj
  have hPi : ∀ x, inner ℝ x (x - p x x) = ‖x - p x x‖ ^ 2 := by
    intro x
    exact inner_sub_starProjection p hp_proj x
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = δ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hddef]
  have hd0 : 0 < d := by rw [hddef]; exact Real.rpow_pos_of_pos hδ _
  have hd4 : d ^ 4 = δ := by
    rw [hddef, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hd1 : d < 1 := by
    rw [hddef]; exact Real.rpow_lt_one hδ.le (by linarith) (by norm_num)
  have hδd : δ ≤ d := by
    rw [← hd4]
    calc d ^ 4 ≤ d ^ 1 := pow_le_pow_of_le_one hd0.le hd1.le (by norm_num)
      _ = d := pow_one d
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = |Real.log lam| := ⟨_, rfl⟩
  rw [← hLdef]
  have hLeq : L = Real.log lam⁻¹ := by
    rw [hLdef, Real.log_inv, abs_of_neg (Real.log_neg hlam hlam1)]
  have hL1 : 1 < L := by
    rw [hLeq]
    have h4 : (4 : ℝ) < lam⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hlam]; linarith
    have h5 : Real.log 4 < Real.log lam⁻¹ := Real.log_lt_log (by norm_num) h4
    have hlog4 : 1 < Real.log 4 := by
      have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        have := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
        linarith
      have h2 : Real.exp (1 / 2) < 2 := by
        have he : Real.exp (1 / 2) = (Real.exp (-1 / 2))⁻¹ := by
          rw [← Real.exp_neg]; norm_num
        rw [he, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have h3 : Real.exp 1 < 4 := by
        have he : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he]
        have h0 : 0 < Real.exp (1 / 2) := Real.exp_pos _
        calc Real.exp (1 / 2) ^ 2 = Real.exp (1 / 2) * Real.exp (1 / 2) := sq _
          _ < 2 * 2 := mul_lt_mul'' h2 h2 h0.le h0.le
          _ = 4 := by norm_num
      have := Real.log_lt_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at this
    linarith
  have hμB : ∀ r, r ≤ 1 → V.weight (closedBall 0 r) < ⊤ := by
    intro r hr
    have hBr : closedBall (0 : Amb n ℓ) r ⊆ U := (closedBall_subset_closedBall hr).trans hB1
    exact lt_top_iff_ne_top.2 (V.weight_finite_on_compact _ (isCompact_closedBall 0 r) hBr)
  have hμ1 : V.weight (closedBall 0 1) < ⊤ := hμB 1 le_rfl
  have hμsub : ∀ S, S ⊆ closedBall (0 : Amb n ℓ) 1 → V.weight S < ⊤ := fun S hS =>
    (measure_mono hS).trans_lt hμ1
  have hΛ1 : (V.weight (closedBall 0 1)).toReal ≤ Λ := ENNReal.toReal_le_of_le_ofReal hΛ.le hΛV
  have hrpow : ∀ t : ℝ, 0 < t → t ^ (1 - (n : ℝ)) = (t ^ (n - 1))⁻¹ := by
    intro t ht
    rw [show (1 - (n : ℝ)) = -((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; push_cast; ring,
      Real.rpow_neg ht.le, Real.rpow_natCast]
  have hHr : ∀ t ∈ Icc lam 1,
      ∫ x in closedBall (0 : Amb n ℓ) t, ‖H x‖ ∂V.weight ≤ δ * t ^ (n - 1) := by
    intro t ht
    have h := hhyp t ht
    have ht0 : 0 < t := lt_of_lt_of_le hlam ht.1
    have habs := abs_nonneg ((V.weight (closedBall 0 1)).toReal / ω -
      (V.weight (closedBall 0 lam)).toReal / (ω * lam ^ n))
    rw [hrpow t ht0] at h
    have h2 : (t ^ (n - 1))⁻¹ * ∫ x in closedBall (0 : Amb n ℓ) t, ‖H x‖ ∂V.weight ≤ δ := by
      linarith
    rw [inv_mul_le_iff₀ (pow_pos ht0 _)] at h2
    calc _ ≤ t ^ (n - 1) * δ := h2
      _ = δ * t ^ (n - 1) := mul_comm _ _
  have hpinch : |(V.weight (closedBall 0 1)).toReal -
      (V.weight (closedBall 0 lam)).toReal / lam ^ n| ≤ ω * δ := by
    have h := hhyp 1 ⟨hlam1.le, le_rfl⟩
    have hnn : 0 ≤ (1 : ℝ) ^ (1 - (n : ℝ)) *
        ∫ x in closedBall (0 : Amb n ℓ) 1, ‖H x‖ ∂V.weight := by
      rw [Real.one_rpow, one_mul]
      exact setIntegral_nonneg measurableSet_closedBall fun x _ => norm_nonneg _
    have h1 : |(V.weight (closedBall 0 1)).toReal / ω -
        (V.weight (closedBall 0 lam)).toReal / (ω * lam ^ n)| ≤ δ := by linarith
    have heq : (V.weight (closedBall 0 1)).toReal / ω -
        (V.weight (closedBall 0 lam)).toReal / (ω * lam ^ n) =
        ((V.weight (closedBall 0 1)).toReal - (V.weight (closedBall 0 lam)).toReal / lam ^ n) /
          ω := by
      field_simp
    rw [heq, abs_div, abs_of_pos hω, div_le_iff₀ hω] at h1
    linarith
  have hP2 : ∀ σ, lam ≤ σ → σ ≤ 1 →
      |((V.weight (closedBall 0 1)).toReal - (V.weight (closedBall 0 σ)).toReal / σ ^ n) -
        ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ,
          ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ∂V.weight| ≤ δ * (2 + Real.log σ⁻¹) :=
    fun σ hσ hσ1 => conicalMonotonicityIdentity hn hU V p H hLoc hdiv hT1 hT2 hPx hPi hB1 σ δ (lt_of_lt_of_le hlam hσ)
      hσ1 (fun t ht => hHr t ⟨le_trans hσ ht.1, ht.2⟩)
  have hI_nonneg : ∀ σ, 0 ≤ ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 σ,
      ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ∂V.weight :=
    fun σ => setIntegral_nonneg (measurableSet_closedBall.diff measurableSet_closedBall)
      fun x _ => by positivity
  have hlogσ : ∀ σ, lam ≤ σ → Real.log σ⁻¹ ≤ L := by
    intro σ hσ
    rw [hLeq]
    exact Real.log_le_log (inv_pos.2 (lt_of_lt_of_le hlam hσ)) (inv_anti₀ hlam hσ)
  have hdens : ∀ σ, lam ≤ σ → σ ≤ 1 →
      (V.weight (closedBall 0 σ)).toReal / σ ^ n ≤ Λ + 3 * δ * L := by
    intro σ hσ hσ1
    have h := hP2 σ hσ hσ1
    rw [abs_le] at h
    have h0 := hI_nonneg σ
    have h1 : δ * Real.log σ⁻¹ ≤ δ * L := mul_le_mul_of_nonneg_left (hlogσ σ hσ) hδ.le
    have h2 : 2 * δ ≤ 2 * δ * L := le_mul_of_one_le_right (by positivity) hL1.le
    have e : δ * (2 + Real.log σ⁻¹) = 2 * δ + δ * Real.log σ⁻¹ := by ring
    have e2 : 3 * δ * L = 2 * δ * L + δ * L := by ring
    linarith [h.1]
  have hA1 : ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
      ‖x - p x x‖ ^ 2 / ‖x‖ ^ (n + 2) ∂V.weight ≤ (ω + 3) * δ * L := by
    have h := hP2 lam le_rfl hlam1.le
    rw [abs_le] at h
    have h1 : δ * Real.log lam⁻¹ = δ * L := by rw [hLeq]
    have h2 : ω * δ ≤ ω * δ * L := le_mul_of_one_le_right (by positivity) hL1.le
    have h3 : 2 * δ ≤ 2 * δ * L := le_mul_of_one_le_right (by positivity) hL1.le
    have e : δ * (2 + Real.log lam⁻¹) = 2 * δ + δ * Real.log lam⁻¹ := by ring
    have e2 : (ω + 3) * δ * L = ω * δ * L + 2 * δ * L + δ * L := by ring
    rw [abs_le] at hpinch
    linarith [hpinch.1, hpinch.2, h.1, h.2]
  have hξ0 : 0 < ‖ξ‖ := by rw [hξ]; linarith
  have hball1 : ∀ r, r ≤ ρ → closedBall ξ r ⊆ closedBall (0 : Amb n ℓ) 1 := by
    intro r hr y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖ξ + (y - ξ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ξ‖ + ‖y - ξ‖ := norm_add_le _ _
      _ ≤ 1 := by rw [hξ]; linarith
  have hballτ : closedBall (τ • ξ) (τ * ρ) ⊆ closedBall (0 : Amb n ℓ) τ := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖τ • ξ + (y - τ • ξ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖τ • ξ‖ + ‖y - τ • ξ‖ := norm_add_le _ _
      _ ≤ τ * (1 - θ) + τ * ρ := by
          rw [norm_smul, Real.norm_of_nonneg hτ0.le, hξ]
          linarith
      _ ≤ τ := by
          have he : τ * (1 - θ) + τ * ρ = τ * (1 - θ + ρ) := by ring
          rw [he]
          exact mul_le_of_le_one_right hτ0.le (by linarith)
  have hτB1 : closedBall (τ • ξ) (τ * ρ) ⊆ closedBall (0 : Amb n ℓ) 1 :=
    hballτ.trans (closedBall_subset_closedBall hτ1)
  have hconv : ∀ (S1 S2 : Set (Amb n ℓ)) (c e : ℝ), V.weight S1 < ⊤ → V.weight S2 < ⊤ →
      0 ≤ c → 0 ≤ e → (V.weight S1).toReal ≤ c * (V.weight S2).toReal + e →
      V.weight S1 ≤ ENNReal.ofReal c * V.weight S2 + ENNReal.ofReal e := by
    intro S1 S2 c e h1 h2 hc he h
    rw [← ENNReal.ofReal_toReal h1.ne, ← ENNReal.ofReal_toReal h2.ne, ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (mul_nonneg hc ENNReal.toReal_nonneg) he]
    exact ENNReal.ofReal_le_ofReal h
  have hconv2 : ∀ (S2 S3 : Set (Amb n ℓ)) (c e : ℝ), V.weight S2 < ⊤ →
      V.weight (S3 ∩ closedBall 0 1) < ⊤ → 0 ≤ c → 0 ≤ e →
      c * (V.weight S2).toReal ≤ (V.weight (S3 ∩ closedBall 0 1)).toReal + e →
      ENNReal.ofReal c * V.weight S2 ≤ V.weight S3 + ENNReal.ofReal e := by
    intro S2 S3 c e h2 h3 hc he h
    calc ENNReal.ofReal c * V.weight S2 = ENNReal.ofReal (c * (V.weight S2).toReal) := by
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal h2.ne]
      _ ≤ ENNReal.ofReal ((V.weight (S3 ∩ closedBall 0 1)).toReal + e) :=
          ENNReal.ofReal_le_ofReal h
      _ = V.weight (S3 ∩ closedBall 0 1) + ENNReal.ofReal e := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg he, ENNReal.ofReal_toReal h3.ne]
      _ ≤ V.weight S3 + ENNReal.ofReal e := add_le_add (measure_mono inter_subset_left) le_rfl
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Λ + 3 + (2 * (ω + 3) * (1 + KS) + 2 * KS * (Λ + 3) * (n + 1) + 4 * n) :=
    ⟨_, rfl⟩
  rw [← hCdef]
  have hC : Λ + 3 ≤ C := by
    rw [hCdef]
    have : 0 ≤ 2 * (ω + 3) * (1 + KS) + 2 * KS * (Λ + 3) * (n + 1) + 4 * n := by positivity
    linarith
  have hCdL0 : 0 ≤ C * d * L := by
    have : 0 ≤ C := by linarith
    positivity
  have hdensτ := hdens τ hlamτ hτ1
  have h1dρ : (1 - d) * ρ ≤ ρ := by
    have := mul_le_mul_of_nonneg_right (show 1 - d ≤ 1 by linarith) hρ0.le
    linarith
  by_cases htriv : 1 < d * L
  · have hCdL : Λ + 3 ≤ C * d * L := by
      calc Λ + 3 ≤ C := hC
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (d * L) := mul_le_mul_of_nonneg_left htriv.le (by linarith)
        _ = C * d * L := by ring
    constructor
    · have h1 : (V.weight (closedBall ξ ((1 - d) * ρ))).toReal ≤
          (V.weight (closedBall 0 1)).toReal :=
        ENNReal.toReal_mono hμ1.ne (measure_mono (hball1 _ h1dρ))
      have h2 : 0 ≤ (τ ^ n)⁻¹ * (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal := by positivity
      linarith
    · have h1 : (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤
          (V.weight (closedBall 0 τ)).toReal :=
        ENNReal.toReal_mono (hμB τ hτ1).ne (measure_mono hballτ)
      have h2 : (τ ^ n)⁻¹ * (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal ≤
          (V.weight (closedBall 0 τ)).toReal / τ ^ n := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 3 * δ * L ≤ 3 * d * L := by
        have := mul_le_mul_of_nonneg_right hδd (by linarith : (0 : ℝ) ≤ L)
        linarith
      have h4 : Λ + 3 * d * L ≤ (Λ + 3) * (d * L) := by
        have e : (Λ + 3) * (d * L) - (Λ + 3 * d * L) = Λ * (d * L - 1) := by ring
        have : 0 ≤ Λ * (d * L - 1) := mul_nonneg hΛ.le (by linarith)
        linarith
      have h5 : 0 ≤ (V.weight (closedBall ξ ((1 + d) * ρ) ∩ closedBall 0 1)).toReal :=
        ENNReal.toReal_nonneg
      have h6 : (Λ + 3) * (d * L) ≤ C * d * L := by
        have := mul_le_mul_of_nonneg_right hC (mul_nonneg hd0.le (by linarith : (0 : ℝ) ≤ L))
        have e : C * d * L = C * (d * L) := by ring
        linarith
      linarith
  · push Not at htriv
    have hL0 : 0 ≤ L := by linarith
    have hδL : δ * L ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hδd hL0) htriv
    have hmass : ∀ t ∈ Icc lam 1, (V.weight (closedBall 0 t)).toReal ≤ (Λ + 3) * t ^ n := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hlam ht.1
      have h := hdens t ht.1 ht.2
      rw [div_le_iff₀ (pow_pos ht0 n)] at h
      have h' : Λ + 3 * δ * L ≤ Λ + 3 := by
        have : 3 * δ * L = 3 * (δ * L) := by ring
        linarith
      calc _ ≤ (Λ + 3 * δ * L) * t ^ n := h
        _ ≤ (Λ + 3) * t ^ n := mul_le_mul_of_nonneg_right h' (pow_nonneg ht0.le n)
    have hI2 : ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam, (‖x‖ ^ n)⁻¹ ∂V.weight ≤
        (Λ + 3) * (1 + n * L) := by
      have h := conicalLayerCake V.weight (fun _ => (1 : ℝ)) n lam 1 (Λ + 3) hlam hlam1.le hμ1
        (fun _ => zero_le_one) (integrableOn_const hμ1.ne) (fun t ht => by
          rw [setIntegral_const, smul_eq_mul, mul_one]
          exact hmass t ht)
      simp only [mul_one, one_div] at h
      rwa [← hLeq] at h
    have hHB1 : IntegrableOn (fun x => ‖H x‖) (closedBall (0 : Amb n ℓ) 1) V.weight :=
      (hLoc.integrableOn_compact_subset hB1 (isCompact_closedBall 0 1)).norm
    have hI3 : ∫ x in closedBall (0 : Amb n ℓ) 1 \ closedBall 0 lam,
        (‖x‖ ^ (n - 1))⁻¹ * ‖H x‖ ∂V.weight ≤ δ * (1 + ((n - 1 : ℕ) : ℝ) * L) := by
      have h := conicalLayerCake V.weight (fun x => ‖H x‖) (n - 1) lam 1 δ hlam hlam1.le hμ1
        (fun x => norm_nonneg _) hHB1 hHr
      simp only [one_div] at h
      rwa [← hLeq] at h
    obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = KS / d := ⟨_, rfl⟩
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (d ^ 2)⁻¹ := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκdef]; exact div_nonneg hKS0 hd0.le
    have hε0 : 0 < ε := by rw [hεdef]; positivity
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    have hρ1 : ρ ≤ 1 := by linarith
    have hE : ∀ (I1 I2 I3 : ℝ), I1 ≤ (ω + 3) * δ * L → I2 ≤ (Λ + 3) * (1 + n * L) →
        I3 ≤ δ * (1 + ((n - 1 : ℕ) : ℝ) * L) →
        (2 + 2 * κ * ε) * I1 + 2 * κ / ε * I2 + 4 * ρ * I3 ≤
          (2 * (ω + 3) * (1 + KS) + 2 * KS * (Λ + 3) * (n + 1) + 4 * n) * d * L := by
      intro I1 I2 I3 h1 h2 h3
      have e1 : κ * ε * δ = KS * d := by
        rw [hκdef, hεdef, ← hd4]; field_simp
      have e2 : 2 * κ / ε = 2 * KS * d := by
        rw [hκdef, hεdef]; field_simp
      have hc1 : 0 ≤ 2 + 2 * κ * ε := by positivity
      have hc2 : 0 ≤ 2 * κ / ε := by positivity
      have hc3 : 0 ≤ 4 * ρ := by positivity
      have t1 : (2 + 2 * κ * ε) * ((ω + 3) * δ * L) ≤ 2 * (ω + 3) * (1 + KS) * d * L := by
        calc (2 + 2 * κ * ε) * ((ω + 3) * δ * L) =
              2 * (ω + 3) * δ * L + 2 * (ω + 3) * L * (κ * ε * δ) := by ring
          _ = 2 * (ω + 3) * δ * L + 2 * (ω + 3) * L * (KS * d) := by rw [e1]
          _ ≤ 2 * (ω + 3) * d * L + 2 * (ω + 3) * L * (KS * d) := by
              have := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hδd (by positivity : (0 : ℝ) ≤ 2 * (ω + 3))) hL0
              linarith
          _ = 2 * (ω + 3) * (1 + KS) * d * L := by ring
      have t2 : 2 * κ / ε * ((Λ + 3) * (1 + n * L)) ≤ 2 * KS * (Λ + 3) * (n + 1) * d * L := by
        have hnL : 1 + n * L ≤ (n + 1) * L := by
          have : (n + 1) * L - (1 + n * L) = L - 1 := by ring
          linarith
        calc 2 * κ / ε * ((Λ + 3) * (1 + n * L)) = 2 * KS * d * (Λ + 3) * (1 + n * L) := by
              rw [e2]; ring
          _ ≤ 2 * KS * d * (Λ + 3) * ((n + 1) * L) :=
              mul_le_mul_of_nonneg_left hnL (by positivity)
          _ = 2 * KS * (Λ + 3) * (n + 1) * d * L := by ring
      have t3 : 4 * ρ * (δ * (1 + ((n - 1 : ℕ) : ℝ) * L)) ≤ 4 * n * d * L := by
        have hnL : 1 + ((n - 1 : ℕ) : ℝ) * L ≤ n * L := by
          rw [Nat.cast_sub hn, Nat.cast_one]
          have : n * L - (1 + (n - 1) * L) = L - 1 := by ring
          linarith
        have hnn : 0 ≤ 1 + ((n - 1 : ℕ) : ℝ) * L :=
          add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hL0)
        calc 4 * ρ * (δ * (1 + ((n - 1 : ℕ) : ℝ) * L)) ≤ (4 * 1) * (d * (n * L)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hρ1 (by norm_num))
                (mul_le_mul hδd hnL hnn hd0.le) (mul_nonneg hδ.le hnn) (by norm_num)
          _ = 4 * n * d * L := by ring
      have u1 := mul_le_mul_of_nonneg_left h1 hc1
      have u2 := mul_le_mul_of_nonneg_left h2 hc2
      have u3 := mul_le_mul_of_nonneg_left h3 hc3
      have e3 : (2 * (ω + 3) * (1 + KS) + 2 * KS * (Λ + 3) * (n + 1) + 4 * n) * d * L =
          2 * (ω + 3) * (1 + KS) * d * L + 2 * KS * (Λ + 3) * (n + 1) * d * L + 4 * n * d * L := by
        ring
      linarith
    have hEC : (2 * (ω + 3) * (1 + KS) + 2 * KS * (Λ + 3) * (n + 1) + 4 * n) * d * L ≤
        C * d * L := by
      apply mul_le_mul_of_nonneg_right _ hL0
      apply mul_le_mul_of_nonneg_right _ hd0.le
      rw [hCdef]
      linarith
    have hdρ : 0 < d * ρ := mul_pos hd0 hρ0
    have hprof : ∀ c : ℝ,
        ContDiff ℝ 1 (fun t => Real.smoothTransition ((c - t) / (d * ρ))) ∧
        (∀ t, 0 ≤ Real.smoothTransition ((c - t) / (d * ρ)) ∧
          Real.smoothTransition ((c - t) / (d * ρ)) ≤ 1) ∧
        (∀ t, t ≤ c - d * ρ → Real.smoothTransition ((c - t) / (d * ρ)) = 1) ∧
        (∀ t, c ≤ t → Real.smoothTransition ((c - t) / (d * ρ)) = 0) ∧
        (∀ t, |deriv (fun t => Real.smoothTransition ((c - t) / (d * ρ))) t| ≤ κ / ρ) := by
      intro c
      refine ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _),
        fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div hdρ).2 (by linarith)),
        fun t ht => Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hdρ.le), fun t => ?_⟩
      have hin : HasDerivAt (fun t : ℝ => (c - t) / (d * ρ)) (-1 / (d * ρ)) t := by
        have := ((hasDerivAt_id t).const_sub c).div_const (d * ρ)
        simpa using this
      have hS : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((c - t) / (d * ρ)))
          ((c - t) / (d * ρ)) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hcomp0 := HasDerivAt.comp t hS hin
      have hcomp : HasDerivAt (fun t => Real.smoothTransition ((c - t) / (d * ρ)))
          (deriv Real.smoothTransition ((c - t) / (d * ρ)) * (-1 / (d * ρ))) t := hcomp0
      rw [hcomp.deriv, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hdρ, hκdef]
      calc |deriv Real.smoothTransition ((c - t) / (d * ρ))| * (1 / (d * ρ)) ≤
            KS * (1 / (d * ρ)) := mul_le_mul_of_nonneg_right (hKS _) (by positivity)
        _ = KS / d / ρ := by field_simp
    have hprofcd : ∀ c : ℝ, 0 < c - d * ρ →
        ContDiff ℝ 1 (fun y : Amb n ℓ => Real.smoothTransition ((c - ‖y - ξ‖) / (d * ρ))) := by
      intro c hc
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y = ξ
      · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        filter_upwards [ball_mem_nhds y hc] with z hz
        rw [hy, mem_ball, dist_eq_norm] at hz
        exact (hprof c).2.2.1 _ hz.le
      · exact (hprof c).1.contDiffAt.comp y
          ((contDiffAt_norm ℝ (sub_ne_zero.2 hy)).comp y (contDiffAt_id.sub contDiffAt_const))
    have hlamτ2 : lam ≤ τ * (1 / 2) := by linarith
    have hb1 : ‖ξ‖ + ρ ≤ 1 := by rw [hξ]; linarith
    have hhalf : 1 / 2 < ‖ξ‖ - ρ := by rw [hξ]; linarith
    have hnorm_lo : ∀ y : Amb n ℓ, ‖ξ‖ - ‖y - ξ‖ ≤ ‖y‖ := by
      intro y
      have := norm_sub_norm_le ξ y
      rw [norm_sub_rev ξ y] at this
      linarith
    have hnorm_hi : ∀ y : Amb n ℓ, ‖y‖ ≤ ‖ξ‖ + ‖y - ξ‖ := by
      intro y
      calc ‖y‖ = ‖ξ + (y - ξ)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ξ‖ + ‖y - ξ‖ := norm_add_le _ _
    have hint_le_ind : ∀ (f : Amb n ℓ → ℝ) (S : Set (Amb n ℓ)), MeasurableSet S →
        S ⊆ closedBall 0 1 → Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ S.indicator 1 x) →
        ∫ x, f x ∂V.weight ≤ (V.weight S).toReal := by
      intro f S hS hS1 hf hf0 hfS
      have hint : Integrable (S.indicator (1 : Amb n ℓ → ℝ)) V.weight := by
        rw [integrable_indicator_iff hS]
        exact integrableOn_const (hμsub S hS1).ne
      have hfint : Integrable f V.weight := hint.mono' hf.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hf0 x)]; exact hfS x)
      calc ∫ x, f x ∂V.weight ≤ ∫ x, S.indicator 1 x ∂V.weight :=
            integral_mono hfint hint hfS
        _ = (V.weight S).toReal := by rw [integral_indicator_one hS, measureReal_def]
    have hind_le_int : ∀ (f : Amb n ℓ → ℝ) (S : Set (Amb n ℓ)), MeasurableSet S →
        S ⊆ closedBall 0 1 → Integrable f V.weight → (∀ x, S.indicator 1 x ≤ f x) →
        (V.weight S).toReal ≤ ∫ x, f x ∂V.weight := by
      intro f S hS hS1 hfint hfS
      have hint : Integrable (S.indicator (1 : Amb n ℓ → ℝ)) V.weight := by
        rw [integrable_indicator_iff hS]
        exact integrableOn_const (hμsub S hS1).ne
      calc (V.weight S).toReal = ∫ x, S.indicator 1 x ∂V.weight := by
            rw [integral_indicator_one hS, measureReal_def]
        _ ≤ ∫ x, f x ∂V.weight := integral_mono hint hfint hfS
    have hφρcd := hprofcd ρ (by
      have e : ρ - d * ρ = (1 - d) * ρ := by ring
      rw [e]; exact mul_pos (by linarith) hρ0)
    have hP4a := conicalTestFunctionEstimate hn V p H hLoc hdiv hT1 hT2 hPx hPi hB1 lam (1 / 2) (‖ξ‖ + ρ) τ ρ κ ε ξ hlam
      hlamτ2 hb1 hτ0 hτ1 hρ0 hε0 (fun _ => (1 : ℝ))
      (fun t => Real.smoothTransition ((ρ - t) / (d * ρ)))
      contDiff_const (hprof ρ).1 (fun _ => ⟨zero_le_one, le_rfl⟩) (hprof ρ).2.1
      (fun α β _ => by simp) (hprof ρ).2.2.2.2
      (fun t ht => (hprof ρ).2.2.2.1 t (by linarith)) (contDiff_const.mul hφρcd)
      (fun y hy => by
        have hne : Real.smoothTransition ((ρ - ‖y - ξ‖) / (d * ρ)) ≠ 0 := by
          intro h; apply hy; rw [h, mul_zero]
        have hlt : ‖y - ξ‖ < ρ := by
          by_contra h
          push Not at h
          exact hne ((hprof ρ).2.2.2.1 _ h)
        exact ⟨by linarith [hnorm_lo y], by linarith [hnorm_hi y]⟩)
    have hEa := hE _ _ _ hA1 hI2 hI3
    simp only [one_mul] at hP4a
    have hlow : (V.weight (closedBall ξ ((1 - d) * ρ))).toReal ≤
        ∫ x, Real.smoothTransition ((ρ - ‖x - ξ‖) / (d * ρ)) ∂V.weight := by
      apply hind_le_int _ _ measurableSet_closedBall (hball1 _ h1dρ)
      · have hint : Integrable ((closedBall ξ ρ).indicator (1 : Amb n ℓ → ℝ)) V.weight := by
          rw [integrable_indicator_iff measurableSet_closedBall]
          exact integrableOn_const (hμsub _ (hball1 ρ le_rfl)).ne
        refine hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg ((hprof ρ).2.1 _).1]
        by_cases hx : x ∈ closedBall ξ ρ
        · rw [indicator_of_mem hx, Pi.one_apply]; exact ((hprof ρ).2.1 _).2
        · rw [indicator_of_notMem hx]
          rw [mem_closedBall, dist_eq_norm, not_le] at hx
          rw [(hprof ρ).2.2.2.1 _ hx.le]
      · intro x
        by_cases hx : x ∈ closedBall ξ ((1 - d) * ρ)
        · rw [indicator_of_mem hx, Pi.one_apply]
          rw [mem_closedBall, dist_eq_norm] at hx
          rw [(hprof ρ).2.2.1 _ (by linarith)]
        · rw [indicator_of_notMem hx]; exact ((hprof ρ).2.1 _).1
    have hup : ∫ x, Real.smoothTransition ((ρ - ‖τ⁻¹ • x - ξ‖) / (d * ρ)) ∂V.weight ≤
        (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal := by
      apply hint_le_ind _ _ measurableSet_closedBall hτB1 (by fun_prop)
        (fun x => ((hprof ρ).2.1 _).1)
      intro x
      by_cases hx : ‖τ⁻¹ • x - ξ‖ < ρ
      · have hmem : x ∈ closedBall (τ • ξ) (τ * ρ) := by
          rw [mem_closedBall, dist_eq_norm]
          have he : x - τ • ξ = τ • (τ⁻¹ • x - ξ) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul]
          rw [he, norm_smul, Real.norm_of_nonneg hτ0.le]
          exact mul_le_mul_of_nonneg_left hx.le hτ0.le
        rw [indicator_of_mem hmem, Pi.one_apply]; exact ((hprof ρ).2.1 _).2
      · push Not at hx
        rw [(hprof ρ).2.2.2.1 _ hx]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    have hfirst : (V.weight (closedBall ξ ((1 - d) * ρ))).toReal ≤
        (τ ^ n)⁻¹ * (V.weight (closedBall (τ • ξ) (τ * ρ))).toReal + C * d * L := by
      rw [abs_le] at hP4a
      have h1 := mul_le_mul_of_nonneg_left hup (inv_nonneg.2 (pow_nonneg hτ0.le n))
      linarith [hP4a.1]
    refine ⟨hfirst, ?_⟩
    have hEb := hE _ _ _ hA1 hI2 hI3
    exact conicalSecondInequality hn V p H hLoc hdiv hT1 hT2 hPx hPi hB1
      hweight hμ1 hμsub lam ξ hξ0 ρ τ d L C KS ω κ ε Λ
      hlam hlamτ2 hb1 hhalf hρ0 hτ0 hτ1 hd1 hε0 hτB1 hprof hprofcd
      hEb hEC

theorem conical_approximation : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ Λ : ℝ, 0 < Λ → ∃ C : ℝ,
  ∀ (lam θ δ : ℝ), 0 < lam → lam < 1 / 4 → 0 < θ → θ < 1 / 4 → 0 < δ → δ < 1 / 4 →
  ∀ ξ : EuclideanSpace ℝ (Fin (n + ℓ)), ‖ξ‖ = 1 - θ →
  ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), IsOpen U → closedBall 0 1 ⊆ U →
  ∀ (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θm : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ),
    V.isVarifoldOf M θm → V.hasMeanCurvature H →
    (∀ r ∈ Icc lam 1,
      |(V.weight (closedBall 0 1)).toReal / euclideanUnitBallVolume n -
          (V.weight (closedBall 0 lam)).toReal / (euclideanUnitBallVolume n * lam ^ n)| +
        r ^ (1 - (n : ℝ)) * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) r, ‖H x‖ ∂V.weight ≤ δ) →
    V.weight (closedBall 0 1) ≤ ENNReal.ofReal Λ →
  ∀ ρ ∈ Ioc 0 θ, ∀ τ ∈ Icc (2 * lam) 1,
    V.weight (closedBall ξ ((1 - δ ^ (1 / 4 : ℝ)) * ρ)) ≤
        ENNReal.ofReal (τ ^ n)⁻¹ * V.weight (closedBall (τ • ξ) (τ * ρ)) +
          ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ) * |Real.log lam|) ∧
      ENNReal.ofReal (τ ^ n)⁻¹ * V.weight (closedBall (τ • ξ) (τ * ρ)) ≤
        V.weight (closedBall ξ ((1 + δ ^ (1 / 4 : ℝ)) * ρ)) +
          ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ) * |Real.log lam|) := by
  intro n ℓ hn Λ hΛ
  obtain ⟨C, hC0, hC⟩ := conicalAssembly n ℓ hn Λ hΛ
  refine ⟨C, ?_⟩
  intro lam θ δ hlam hlam4 hθ hθ4 hδ hδ4 ξ hξ U hU hB1 V H M θm hV hH hhyp hΛV
  obtain ⟨p, hp_meas, hp_plane, hp_proj, hp_div⟩ :=
    exists_tangentProjection_divergence V hV hH
  intro ρ hρ τ hτ
  have hτ0 : 0 < τ := by linarith [hlam, hτ.1]
  obtain ⟨hreal1, hreal2⟩ := hC lam θ δ hlam hlam4 hθ hθ4 hδ hδ4 ξ hξ U hU hB1 V p H
    hp_meas hp_plane hp_proj hH.1 hp_div (weight_singleton_eq_zero_of_isVarifoldOf hV hn)
    hhyp hΛV ρ hρ τ hτ
  let d : ℝ := δ ^ (1 / 4 : ℝ)
  have hd0 : 0 < d := Real.rpow_pos_of_pos hδ _
  have hd1 : d < 1 := Real.rpow_lt_one hδ.le (by linarith) (by norm_num)
  have hS1 : closedBall ξ ((1 - δ ^ (1 / 4 : ℝ)) * ρ) ⊆ closedBall (0 : Amb n ℓ) 1 :=
    conical_first_ball_subset hξ hθ4 hρ.1 hρ.2 hδ hδ4
  have hS2 : closedBall (τ • ξ) (τ * ρ) ⊆ closedBall (0 : Amb n ℓ) 1 :=
    conical_second_ball_subset hξ hθ4 hρ.1 hρ.2 hτ0 hτ.2
  have hμ1 : V.weight (closedBall (0 : Amb n ℓ) 1) < ⊤ :=
    lt_top_iff_ne_top.2 (V.weight_finite_on_compact _ (isCompact_closedBall 0 1) hB1)
  have hfin1 : V.weight (closedBall ξ ((1 - δ ^ (1 / 4 : ℝ)) * ρ)) < ⊤ :=
    lt_top_iff_ne_top.2 (V.weight_finite_on_compact _
      (isCompact_closedBall ξ ((1 - δ ^ (1 / 4 : ℝ)) * ρ)) (hS1.trans hB1))
  have hfin2 : V.weight (closedBall (τ • ξ) (τ * ρ)) < ⊤ :=
    lt_top_iff_ne_top.2 (V.weight_finite_on_compact _
      (isCompact_closedBall (τ • ξ) (τ * ρ)) (hS2.trans hB1))
  have hfin3 : V.weight (closedBall ξ ((1 + δ ^ (1 / 4 : ℝ)) * ρ) ∩
      closedBall (0 : Amb n ℓ) 1) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt hμ1
  have hCdL0 : 0 ≤ C * δ ^ (1 / 4 : ℝ) * |Real.log lam| := by
    positivity
  refine ⟨?_, ?_⟩
  · exact conicalConvertFirst (n := n) (ℓ := ℓ) (U := U) V
      (closedBall ξ ((1 - δ ^ (1 / 4 : ℝ)) * ρ)) (closedBall (τ • ξ) (τ * ρ))
      ((τ ^ n)⁻¹) (C * δ ^ (1 / 4 : ℝ) * |Real.log lam|)
      hfin1 hfin2 (inv_nonneg.2 (pow_nonneg hτ0.le n)) hCdL0 hreal1
  · exact conicalConvertSecond (n := n) (ℓ := ℓ) (U := U) V
      (closedBall (τ • ξ) (τ * ρ)) (closedBall ξ ((1 + δ ^ (1 / 4 : ℝ)) * ρ))
      ((τ ^ n)⁻¹) (C * δ ^ (1 / 4 : ℝ) * |Real.log lam|)
      hfin2 hfin3 (inv_nonneg.2 (pow_nonneg hτ0.le n)) hCdL0 hreal2
end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
