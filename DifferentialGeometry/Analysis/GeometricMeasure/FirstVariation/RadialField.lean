/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.MeanCurvatureBoundary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

open Filter Function MeasureTheory Module Set Topology
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_radial_vector_field (γ : ℝ → ℝ) (ξ x : E) (hγ : ContDiff ℝ 1 γ) :
    HasFDerivAt (fun y : E ↦ γ ‖y - ξ‖ • (y - ξ))
      (γ ‖x - ξ‖ • ContinuousLinearMap.id ℝ E +
        (deriv γ ‖x - ξ‖ / ‖x - ξ‖) • (innerSL ℝ (x - ξ)).smulRight (x - ξ)) x := by
  have hγd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  rcases eq_or_ne x ξ with rfl | hx
  · simp only [sub_self, norm_zero, div_zero, zero_smul, add_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h1 : Tendsto (fun v : E ↦ γ ‖v‖ - γ 0) (𝓝 0) (𝓝 0) := by
      have h := (hγd.continuous.tendsto (‖(0 : E)‖)).comp (continuous_norm.tendsto 0)
      simpa [Function.comp_def] using h.sub_const (γ 0)
    have h2 : (fun v : E ↦ (γ ‖v‖ - γ 0) • v) =o[𝓝 0] fun v ↦ v := by
      have h := ((Asymptotics.isLittleO_one_iff ℝ).2 h1).smul_isBigO
        (Asymptotics.isBigO_refl (fun v : E ↦ v) (𝓝 0))
      simpa only [one_smul] using h
    refine h2.congr_left fun v ↦ ?_
    simp [sub_smul]
  · have hr : 0 < ‖x - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have hsub : HasFDerivAt (fun y : E ↦ y - ξ) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const ξ
    have hnorm : HasFDerivAt (fun y : E ↦ ‖y - ξ‖) (‖x - ξ‖⁻¹ • innerSL ℝ (x - ξ)) x := by
      have h := hsub.norm_sq.sqrt (pow_ne_zero 2 hr.ne')
      simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
      refine h.congr_fderiv ?_
      ext v
      simp
      field_simp
    have hφ : HasFDerivAt (fun y : E ↦ γ ‖y - ξ‖)
        (deriv γ ‖x - ξ‖ • ‖x - ξ‖⁻¹ • innerSL ℝ (x - ξ)) x :=
      (hγd ‖x - ξ‖).hasDerivAt.comp_hasFDerivAt x hnorm
    refine (hφ.fun_smul hsub).congr_fderiv ?_
    ext v
    simp [smul_smul, div_eq_mul_inv]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem trace_smul_add_smulRight_comp_starProjection (S : Grassmannian n E) (c : ℝ)
    (F : E →L[ℝ] ℝ) (v : E) :
    LinearMap.trace ℝ E ((c • ContinuousLinearMap.id ℝ E + F.smulRight v).toLinearMap ∘ₗ
        S.starProjection.toLinearMap) = c * (n : ℝ) + F (S.starProjection v) := by
  have hp : LinearMap.trace ℝ E S.starProjection.toLinearMap = (n : ℝ) := by
    change LinearMap.trace ℝ E S.toSubmodule.starProjection.toLinearMap = (n : ℝ)
    rw [Submodule.starProjection, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.trace_comp_comm']
    have hπι : S.toSubmodule.orthogonalProjectionOnto.toLinearMap ∘ₗ
        S.toSubmodule.subtypeL.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [hπι, LinearMap.trace_id, S.finrank_eq]
  have hA : (c • ContinuousLinearMap.id ℝ E + F.smulRight v).toLinearMap ∘ₗ
      S.starProjection.toLinearMap = c • S.starProjection.toLinearMap +
        (F.toLinearMap ∘ₗ S.starProjection.toLinearMap).smulRight v := by
    ext w
    simp
  rw [hA, map_add, map_smul, LinearMap.trace_smulRight, hp, smul_eq_mul]
  rfl

namespace Varifold

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tangentialDivergence_radial_vector_field (h : E → ℝ) (γ : ℝ → ℝ) (ξ x : E)
    (S : Grassmannian n E) (hh : DifferentiableAt ℝ h x) (hγ : ContDiff ℝ 1 γ) :
    tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) x S =
      h x * ((n : ℝ) * γ ‖x - ξ‖ + ‖x - ξ‖ * deriv γ ‖x - ξ‖ *
        (1 - (if ‖x - ξ‖ = 0 then 0 else ‖S.normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2))) +
      γ ‖x - ξ‖ * inner ℝ (x - ξ) (S.starProjection (gradient h x)) := by
  have hX : (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) = fun y ↦ h y • γ ‖y - ξ‖ • (y - ξ) := by
    funext y
    exact mul_smul _ _ _
  have hDX : fderiv ℝ (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) x =
      (h x * γ ‖x - ξ‖) • ContinuousLinearMap.id ℝ E +
        ((h x * (deriv γ ‖x - ξ‖ / ‖x - ξ‖)) • innerSL ℝ (x - ξ) +
          γ ‖x - ξ‖ • fderiv ℝ h x).smulRight (x - ξ) := by
    rw [hX, (hh.hasFDerivAt.fun_smul
      (hasFDerivAt_radial_vector_field γ ξ x hγ)).fderiv]
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    module
  rw [tangentialDivergence, hDX,
    trace_smul_add_smulRight_comp_starProjection S (h x * γ ‖x - ξ‖)
      ((h x * (deriv γ ‖x - ξ‖ / ‖x - ξ‖)) • innerSL ℝ (x - ξ) +
        γ ‖x - ξ‖ • fderiv ℝ h x) (x - ξ)]
  have hgrad : fderiv ℝ h x (S.starProjection (x - ξ)) =
      inner ℝ (x - ξ) (S.starProjection (gradient h x)) := by
    change fderiv ℝ h x (S.toSubmodule.starProjection (x - ξ)) =
      inner ℝ (x - ξ) (S.toSubmodule.starProjection (gradient h x))
    rw [← inner_gradient_left, ← S.toSubmodule.inner_starProjection_left_eq_right,
      real_inner_comm]
  have hpw : inner ℝ (x - ξ) (S.starProjection (x - ξ)) =
      ‖S.starProjection (x - ξ)‖ ^ 2 := by
    change inner ℝ (x - ξ) (S.toSubmodule.starProjection (x - ξ)) =
      ‖S.toSubmodule.starProjection (x - ξ)‖ ^ 2
    calc inner ℝ (x - ξ) (S.toSubmodule.starProjection (x - ξ))
        = inner ℝ (x - ξ) (S.toSubmodule.starProjection
            (S.toSubmodule.starProjection (x - ξ))) := by
          rw [Submodule.starProjection_eq_self_iff.mpr
            (Submodule.starProjection_apply_mem (S.toSubmodule) _)]
      _ = inner ℝ (S.toSubmodule.starProjection (x - ξ))
            (S.toSubmodule.starProjection (x - ξ)) :=
          (S.toSubmodule.inner_starProjection_left_eq_right _ _).symm
      _ = ‖S.toSubmodule.starProjection (x - ξ)‖ ^ 2 := real_inner_self_eq_norm_sq _
  have key : deriv γ ‖x - ξ‖ / ‖x - ξ‖ * ‖S.starProjection (x - ξ)‖ ^ 2 =
      ‖x - ξ‖ * deriv γ ‖x - ξ‖ *
        (1 - (if ‖x - ξ‖ = 0 then 0 else ‖S.normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)) := by
    have hpy := S.toSubmodule.norm_sq_eq_add_norm_sq_starProjection (x - ξ)
    simp only [Grassmannian.normalProjection, Grassmannian.starProjection]
    generalize ‖S.toSubmodule.starProjection (x - ξ)‖ = a at hpy ⊢
    generalize ‖S.toSubmoduleᗮ.starProjection (x - ξ)‖ = b at hpy ⊢
    generalize ‖x - ξ‖ = r at hpy ⊢
    rcases eq_or_ne r 0 with hr | hr
    · simp [hr]
    · rw [show (if r = 0 then (0 : ℝ) else b ^ 2 / r ^ 2) = b ^ 2 / r ^ 2 from by simp [hr],
        show a ^ 2 = r ^ 2 - b ^ 2 by linarith]
      field_simp
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hgrad, hpw]
  linear_combination h x * key

theorem integral_tangentialDivergence_radial_vector_field_of_firstVariation {U : Set E} (V : Varifold n U)
    {W : Set E} (hW : IsOpen W)
    {H : E → E} {h : E → ℝ} {γ : ℝ → ℝ} {ξ : E}
    (hH : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ W →
      V.firstVariation X = -∫ z : E × Grassmannian n E, inner ℝ (X z.1) (H z.1) ∂V.toMeasure)
    (hh : ContDiffOn ℝ 1 h W) (hγ : ContDiff ℝ 1 γ)
    (hX : ContDiff ℝ 1 (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)))
    (hXc : HasCompactSupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)))
    (hXU : tsupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ⊆ W) :
    ∫ z in W ×ˢ (univ : Set (Grassmannian n E)),
        (h z.1 * ((n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ *
          (1 - (if ‖z.1 - ξ‖ = 0 then 0 else ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2))) +
        γ ‖z.1 - ξ‖ * inner ℝ (z.1 - ξ) (z.2.starProjection (gradient h z.1)))
        ∂V.toMeasure =
      -∫ z : E × Grassmannian n E,
        inner ℝ ((h z.1 * γ ‖z.1 - ξ‖) • (z.1 - ξ)) (H z.1) ∂V.toMeasure := by
  have hout : ∀ x ∉ W, x ∉ tsupport fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ) :=
    fun x hxU hx ↦ hxU (hXU hx)
  have hX0 : ∀ x ∉ W, (h x * γ ‖x - ξ‖) • (x - ξ) = 0 :=
    fun x hxU ↦ image_eq_zero_of_notMem_tsupport (f := fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ))
      (hout x hxU)
  have hdiv : V.firstVariation (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) =
      ∫ z : E × Grassmannian n E,
        tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) z.1 z.2 ∂V.toMeasure := rfl
  calc ∫ z in W ×ˢ (univ : Set (Grassmannian n E)),
        (h z.1 * ((n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ *
          (1 - (if ‖z.1 - ξ‖ = 0 then 0 else ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2))) +
        γ ‖z.1 - ξ‖ * inner ℝ (z.1 - ξ) (z.2.starProjection (gradient h z.1)))
        ∂V.toMeasure
      = ∫ z in W ×ˢ (univ : Set (Grassmannian n E)),
          tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) z.1 z.2
          ∂V.toMeasure := by
        refine setIntegral_congr_ae (hW.measurableSet.prod MeasurableSet.univ) ?_
        filter_upwards with z hz
        exact (tangentialDivergence_radial_vector_field h γ ξ z.1 z.2
          (hh.differentiableOn_one.differentiableAt (hW.mem_nhds hz.1)) hγ).symm
    _ = ∫ z : E × Grassmannian n E,
          tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) z.1 z.2
          ∂V.toMeasure := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
        rintro ⟨x, S⟩ hx
        simp only [mem_prod, mem_univ, and_true] at hx
        rw [tangentialDivergence, fderiv_of_notMem_tsupport ℝ (hout x hx)]
        simp
    _ = -∫ z : E × Grassmannian n E,
          inner ℝ ((h z.1 * γ ‖z.1 - ξ‖) • (z.1 - ξ)) (H z.1) ∂V.toMeasure := by
        rw [← hdiv]
        exact hH (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) hX hXc hXU



theorem integral_tangentialDivergence_radial_vector_field_of_hasMeanCurvature {U : Set E} (V : Varifold n U)
    {W : Set E} (hW : IsOpen W)
    {H : E → E} {h : E → ℝ} {γ : ℝ → ℝ} {ξ : E}
    (hH : V.hasMeanCurvature H) (hWU : W ⊆ U)
    (hh : ContDiffOn ℝ 1 h W) (hγ : ContDiff ℝ 1 γ)
    (hX : ContDiff ℝ 1 (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)))
    (hXc : HasCompactSupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)))
    (hXU : tsupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ⊆ W) :
    ∫ z in W ×ˢ (univ : Set (Grassmannian n E)),
        (h z.1 * ((n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ *
          (1 - (if ‖z.1 - ξ‖ = 0 then 0 else ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2))) +
        γ ‖z.1 - ξ‖ * inner ℝ (z.1 - ξ) (z.2.starProjection (gradient h z.1)))
        ∂V.toMeasure =
      -∫ x : E,
        inner ℝ ((h x * γ ‖x - ξ‖) • (x - ξ)) (H x) ∂V.weight := by
  have hout : ∀ x ∉ W, x ∉ tsupport fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ) :=
    fun x hxU hx ↦ hxU (hXU hx)
  have hX0 : ∀ x ∉ W, (h x * γ ‖x - ξ‖) • (x - ξ) = 0 :=
    fun x hxU ↦ image_eq_zero_of_notMem_tsupport (f := fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ))
      (hout x hxU)
  have hdiv : V.firstVariation (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) =
      ∫ z : E × Grassmannian n E,
        tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) z.1 z.2 ∂V.toMeasure := rfl
  calc ∫ z in W ×ˢ (univ : Set (Grassmannian n E)),
        (h z.1 * ((n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ *
          (1 - (if ‖z.1 - ξ‖ = 0 then 0 else ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2))) +
        γ ‖z.1 - ξ‖ * inner ℝ (z.1 - ξ) (z.2.starProjection (gradient h z.1)))
        ∂V.toMeasure
      = ∫ z in W ×ˢ (univ : Set (Grassmannian n E)),
          tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) z.1 z.2
          ∂V.toMeasure := by
        refine setIntegral_congr_ae (hW.measurableSet.prod MeasurableSet.univ) ?_
        filter_upwards with z hz
        exact (tangentialDivergence_radial_vector_field h γ ξ z.1 z.2
          (hh.differentiableOn_one.differentiableAt (hW.mem_nhds hz.1)) hγ).symm
    _ = ∫ z : E × Grassmannian n E,
          tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) z.1 z.2
          ∂V.toMeasure := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
        rintro ⟨x, S⟩ hx
        simp only [mem_prod, mem_univ, and_true] at hx
        rw [tangentialDivergence, fderiv_of_notMem_tsupport ℝ (hout x hx)]
        simp
    _ = -∫ x : E,
          inner ℝ ((h x * γ ‖x - ξ‖) • (x - ξ)) (H x) ∂V.weight := by
        rw [← hdiv]
        exact hH.2 ⟨(fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)), hX, hXc, hXU.trans hWU⟩


end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
