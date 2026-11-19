/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.FirstVariation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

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

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tangentialDivergence_weighted_radial_field (h : E → ℝ) (γ : ℝ → ℝ) (ξ x : E)
    (S : Grassmannian n E) (hh : DifferentiableAt ℝ h x) (hγ : ContDiff ℝ 1 γ) :
    tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) x S =
      h x * ((n : ℝ) * γ ‖x - ξ‖ + ‖x - ξ‖ * deriv γ ‖x - ξ‖ *
        (1 - ‖S.normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)) +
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
      ‖x - ξ‖ * deriv γ ‖x - ξ‖ * (1 - ‖S.normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2) := by
    have hpy := S.toSubmodule.norm_sq_eq_add_norm_sq_starProjection (x - ξ)
    simp only [Grassmannian.normalProjection, Grassmannian.starProjection]
    generalize ‖S.toSubmodule.starProjection (x - ξ)‖ = a at hpy ⊢
    generalize ‖S.toSubmoduleᗮ.starProjection (x - ξ)‖ = b at hpy ⊢
    generalize ‖x - ξ‖ = r at hpy ⊢
    rcases eq_or_ne r 0 with hr | hr
    · simp [hr]
    · rw [show a ^ 2 = r ^ 2 - b ^ 2 by linarith]
      field_simp
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hgrad, hpw]
  linear_combination h x * key

private theorem exists_radius_weightedMonotonicity_data : ∀ (μ : Measure E)
    (P : E → Grassmannian n E) (U : Set E) (H : E → E) (h : E → ℝ) (ξ : E) (ρ : ℝ),
    IsFiniteMeasureOnCompacts μ → AEStronglyMeasurable (fun x ↦ (P x).starProjection) μ →
    IsOpen U → LocallyIntegrableOn H U μ → ContDiffOn ℝ 1 h U →
    tsupport h ∩ closedBall ξ ρ ⊆ U → 0 < ρ →
    ∃ R A : ℝ, ρ < R ∧ tsupport h ∩ closedBall ξ R ⊆ U ∧
      AEStronglyMeasurable h (μ.restrict (closedBall ξ R)) ∧
      AEStronglyMeasurable (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)
        (μ.restrict (closedBall ξ R)) ∧
      (∀ x ∈ closedBall ξ R,
        |h x| ≤ A ∧ |‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2| ≤ 1) ∧
      IntegrableOn (fun x ↦ inner ℝ (x - ξ) ((P x).starProjection (gradient h x)))
        (closedBall ξ R) μ ∧
      IntegrableOn (fun x ↦ inner ℝ (x - ξ) ((P x).starProjection (gradient h x) + h x • H x))
        (closedBall ξ R) μ := by
  intro μ P U H h ξ ρ hμ hP hU hH hh hsub hρ
  have hW : IsOpen ((tsupport h)ᶜ ∪ U) := (isClosed_tsupport h).isOpen_compl.union hU
  have hBW : closedBall ξ ρ ⊆ (tsupport h)ᶜ ∪ U := by
    intro x hx
    by_cases hxt : x ∈ tsupport h
    · exact Or.inr (hsub ⟨hxt, hx⟩)
    · exact Or.inl hxt
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall ξ ρ).exists_cthickening_subset_open hW hBW
  rw [cthickening_closedBall hδ.le hρ.le ξ] at hδW
  obtain ⟨R, hR⟩ : ∃ R, R = δ + ρ := ⟨_, rfl⟩
  rw [← hR] at hδW
  have hρR : ρ < R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hsubR : tsupport h ∩ closedBall ξ R ⊆ U := by
    rintro x ⟨hxt, hxB⟩
    rcases hδW hxB with hx | hx
    · exact absurd hxt hx
    · exact hx
  have hcont : ∀ x ∈ closedBall ξ R, ContinuousAt h x ∧ ContinuousAt (gradient h) x := by
    intro x hx
    by_cases hxU : x ∈ U
    · have hUx : U ∈ 𝓝 x := hU.mem_nhds hxU
      have hDh : ContinuousAt (fderiv ℝ h) x :=
        (hh.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hUx
      exact ⟨hh.continuousOn.continuousAt hUx,
        (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp hDh⟩
    · have hxt : x ∉ tsupport h := fun hxt ↦ hxU (hsubR ⟨hxt, hx⟩)
      have hxn : (tsupport h)ᶜ ∈ 𝓝 x := (isClosed_tsupport h).isOpen_compl.mem_nhds hxt
      have h0 : h =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hxn] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have g0 : gradient h =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
        filter_upwards [hxn] with y hy
        rw [gradient, fderiv_of_notMem_tsupport ℝ hy, map_zero]
      exact ⟨h0.continuousAt, g0.continuousAt⟩
  have hhc : ContinuousOn h (closedBall ξ R) := fun x hx ↦ (hcont x hx).1.continuousWithinAt
  have hgc : ContinuousOn (gradient h) (closedBall ξ R) :=
    fun x hx ↦ (hcont x hx).2.continuousWithinAt
  obtain ⟨A, hA⟩ := (isCompact_closedBall ξ R).exists_bound_of_continuousOn hhc
  obtain ⟨A₁, hA₁⟩ := (isCompact_closedBall ξ R).exists_bound_of_continuousOn hgc
  have hBm : MeasurableSet (closedBall ξ R) := measurableSet_closedBall
  have hhm : AEStronglyMeasurable h (μ.restrict (closedBall ξ R)) :=
    hhc.aestronglyMeasurable hBm
  have hgm : AEStronglyMeasurable (gradient h) (μ.restrict (closedBall ξ R)) :=
    hgc.aestronglyMeasurable hBm
  have hBfin : μ (closedBall ξ R) < ⊤ := (isCompact_closedBall ξ R).measure_lt_top
  have happ : Continuous (Function.uncurry
      fun (L : E →L[ℝ] E) (v : E) ↦ L v) :=
    isBoundedBilinearMap_apply.continuous
  have hTm : AEStronglyMeasurable (fun x ↦ (P x).starProjection (gradient h x))
      (μ.restrict (closedBall ξ R)) :=
    happ.comp_aestronglyMeasurable₂ hP.restrict hgm
  have hTb : ∀ x ∈ closedBall ξ R, ‖(P x).starProjection (gradient h x)‖ ≤ A₁ := fun x hx ↦
    ((P x).toSubmodule.norm_starProjection_apply_le (gradient h x)).trans (hA₁ x hx)
  have hdisp : Continuous fun x : E ↦ x - ξ := continuous_id.sub continuous_const
  have hPperp : AEStronglyMeasurable (fun x ↦ (P x).normalProjection) μ := by
    have : (fun x ↦ (P x).normalProjection) = fun x ↦ 1 - (P x).starProjection := by
      funext x
      exact Submodule.starProjection_orthogonal' (P x).toSubmodule
    rw [this]
    exact aestronglyMeasurable_const.sub hP
  have hqm : AEStronglyMeasurable
      (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2) μ := by
    have hnum : AEStronglyMeasurable
        (fun x ↦ (P x).normalProjection (x - ξ)) μ :=
      happ.comp_aestronglyMeasurable₂ hPperp hdisp.aestronglyMeasurable
    have h1 : AEMeasurable
        (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2) μ :=
      (hnum.norm.pow 2).aemeasurable
    have h2 : AEMeasurable (fun x : E ↦ ‖x - ξ‖ ^ 2) μ :=
      (hdisp.norm.pow 2).measurable.aemeasurable
    exact (h1.div h2).aestronglyMeasurable
  have hqb : ∀ x, |‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2| ≤ 1 := by
    intro x
    have h0 : 0 ≤ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    have h1 : ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 ≤ 1 := div_le_one_of_le₀
      (pow_le_pow_left₀ (norm_nonneg _)
        ((P x).toSubmoduleᗮ.norm_starProjection_apply_le (x - ξ)) 2)
      (sq_nonneg _)
    rw [abs_of_nonneg h0]
    exact h1
  have hF₁ : IntegrableOn (fun x ↦ inner ℝ (x - ξ) ((P x).starProjection (gradient h x)))
      (closedBall ξ R) μ := by
    refine IntegrableOn.of_bound hBfin ?_ (R * A₁) ?_
    · exact continuous_inner.comp_aestronglyMeasurable₂ hdisp.aestronglyMeasurable hTm
    · refine ae_restrict_of_forall_mem hBm fun x hx ↦ ?_
      have hxR : ‖x - ξ‖ ≤ R := by rw [← dist_eq_norm]; exact hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hxR (hTb x hx) (norm_nonneg _) hR0)
  have hK : IsCompact (tsupport h ∩ closedBall ξ R) :=
    (isCompact_closedBall ξ R).inter_left (isClosed_tsupport h)
  have hKm : MeasurableSet (tsupport h ∩ closedBall ξ R) := hK.isClosed.measurableSet
  have hHK : IntegrableOn H (tsupport h ∩ closedBall ξ R) μ :=
    hH.integrableOn_compact_subset hsubR hK
  have hF₂K : IntegrableOn (fun x ↦ inner ℝ (x - ξ) (h x • H x))
      (tsupport h ∩ closedBall ξ R) μ := by
    refine Integrable.mono' (hHK.norm.const_mul (R * A)) ?_ ?_
    · have hhK : AEStronglyMeasurable h (μ.restrict (tsupport h ∩ closedBall ξ R)) :=
        hhm.mono_set inter_subset_right
      exact continuous_inner.comp_aestronglyMeasurable₂ hdisp.aestronglyMeasurable
        (hhK.smul hHK.aestronglyMeasurable)
    · refine ae_restrict_of_forall_mem hKm fun x hx ↦ ?_
      have hxR : ‖x - ξ‖ ≤ R := by rw [← dist_eq_norm]; exact hx.2
      have hhx : ‖h x‖ ≤ A := hA x hx.2
      rw [Real.norm_eq_abs]
      calc |inner ℝ (x - ξ) (h x • H x)| ≤ ‖x - ξ‖ * ‖h x • H x‖ := abs_real_inner_le_norm _ _
        _ = ‖x - ξ‖ * (‖h x‖ * ‖H x‖) := by rw [norm_smul]
        _ ≤ R * (A * ‖H x‖) :=
          mul_le_mul hxR (mul_le_mul_of_nonneg_right hhx (norm_nonneg _)) (by positivity) hR0
        _ = R * A * ‖H x‖ := by ring
  have hF₂ : IntegrableOn (fun x ↦ inner ℝ (x - ξ) (h x • H x)) (closedBall ξ R) μ := by
    refine hF₂K.of_forall_sdiff_eq_zero hBm fun x hx ↦ ?_
    have hxt : x ∉ tsupport h := fun hxt ↦ hx.2 ⟨hxt, hx.1⟩
    simp [image_eq_zero_of_notMem_tsupport hxt]
  refine ⟨R, A, hρR, hsubR, hhm, hqm.restrict, fun x hx ↦ ⟨?_, hqb x⟩, hF₁, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact hA x hx
  · exact (hF₁.add hF₂).congr_fun (fun x _ ↦ (inner_add_right _ _ _).symm) hBm

private theorem integral_cutoff_identity : (∀ (n : ℕ) (μ : Measure (E)) (U : Set (E)) (h q : E → ℝ) (g H : E → E) (φ : ℝ → ℝ) (ξ : E) (c τ R A : ℝ), IsFiniteMeasureOnCompacts μ → tsupport h ∩ closedBall ξ R ⊆ U → (∀ x, x ∉ tsupport h → g x = 0) → AEStronglyMeasurable h (μ.restrict (closedBall ξ R)) → AEStronglyMeasurable q (μ.restrict (closedBall ξ R)) → (∀ x ∈ closedBall ξ R, |h x| ≤ A ∧ |q x| ≤ 1) → IntegrableOn (fun x ↦ inner ℝ (x - ξ) (g x)) (closedBall ξ R) μ → IntegrableOn (fun x ↦ inner ℝ (x - ξ) (g x + h x • H x)) (closedBall ξ R) μ → ContDiff ℝ 1 φ → (∀ t, c ≤ t → φ t = 0) → 0 < τ → c * τ ≤ R → ∫ x in U, (h x * ((n : ℝ) * φ (‖x - ξ‖ / τ) + ‖x - ξ‖ * deriv (fun t ↦ φ (t / τ)) ‖x - ξ‖ * (1 - q x)) + φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x)) ∂μ = -∫ x in U, h x * φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (H x) ∂μ → (n : ℝ) * ∫ x, h x * φ (‖x - ξ‖ / τ) ∂μ + ∫ x, h x * (1 - q x) * (‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ)) ∂μ + ∫ x, φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x + h x • H x) ∂μ = 0) := by
  intro n μ U h q g H φ ξ c τ R A hμ hU hg hhm hqm hbd hgi hGi hφ hφc hτ hcR hRFV
  have hφd : Differentiable ℝ φ := hφ.differentiable_one
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ'0 : ∀ t, c < t → deriv φ t = 0 := by
    intro t ht
    have hev : φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hφc s (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]
  have hout : ∀ x, x ∉ closedBall ξ R →
      φ (‖x - ξ‖ / τ) = 0 ∧ deriv φ (‖x - ξ‖ / τ) = 0 := by
    intro x hx
    have hr : R < ‖x - ξ‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hx
      exact hx
    have hct : c < ‖x - ξ‖ / τ := by
      rw [lt_div_iff₀ hτ]
      linarith
    exact ⟨hφc _ hct.le, hφ'0 _ hct⟩
  have hchain : ∀ s, deriv (fun t ↦ φ (t / τ)) s = deriv φ (s / τ) / τ := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ ↦ t / τ) (1 / τ) s := (hasDerivAt_id s).div_const τ
    have h2 : HasDerivAt φ (deriv φ (s / τ)) (s / τ) := (hφd (s / τ)).hasDerivAt
    have h3 : HasDerivAt (fun t ↦ φ (t / τ)) (deriv φ (s / τ) * (1 / τ)) s := h2.comp s h1
    rw [h3.deriv]
    ring
  have hoff : ∀ x, x ∉ U → x ∉ tsupport h ∨ x ∉ closedBall ξ R :=
    fun x hx ↦ not_and_or.mp fun hx' ↦ hx (hU hx')
  have hLU : ∫ x in U, (h x * ((n : ℝ) * φ (‖x - ξ‖ / τ) +
          ‖x - ξ‖ * deriv (fun t ↦ φ (t / τ)) ‖x - ξ‖ * (1 - q x)) +
        φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x)) ∂μ =
      ∫ x, (h x * ((n : ℝ) * φ (‖x - ξ‖ / τ) +
          ‖x - ξ‖ * deriv (fun t ↦ φ (t / τ)) ‖x - ξ‖ * (1 - q x)) +
        φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x)) ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rcases hoff x hx with hx' | hx'
    · simp [image_eq_zero_of_notMem_tsupport hx', hg x hx']
    · simp [hchain, (hout x hx').1, (hout x hx').2]
  have hQU : ∫ x in U, h x * φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (H x) ∂μ =
      ∫ x, h x * φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (H x) ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rcases hoff x hx with hx' | hx'
    · simp [image_eq_zero_of_notMem_tsupport hx']
    · simp [(hout x hx').1]
  have hBfin : μ (closedBall ξ R) < ⊤ := (isCompact_closedBall ξ R).measure_lt_top
  have hr : Continuous fun x : E ↦ ‖x - ξ‖ / τ :=
    (continuous_id.sub continuous_const).norm.div_const τ
  have hc0 : Continuous fun x : E ↦ φ (‖x - ξ‖ / τ) := hφd.continuous.comp hr
  have hc1 : Continuous fun x : E ↦ ‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ) :=
    hr.mul (hφ'c.comp hr)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall ξ R).exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall ξ R).exists_bound_of_continuousOn hc1.continuousOn
  have hA : ∀ x ∈ closedBall ξ R, 0 ≤ A := fun x hx ↦ (abs_nonneg _).trans (hbd x hx).1
  have hT1 : Integrable (fun x ↦ h x * φ (‖x - ξ‖ / τ)) μ := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall ξ R) ?_ ?_
    · refine IntegrableOn.of_bound hBfin (hhm.mul hc0.aestronglyMeasurable) (A * M₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      rw [norm_mul, Real.norm_eq_abs (h x)]
      exact mul_le_mul (hbd x hx).1 (hM₀ x hx) (norm_nonneg _) (hA x hx)
    · intro x hx
      simp [(hout x hx).1]
  have hT2 : Integrable (fun x ↦ h x * (1 - q x) * (‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ))) μ := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall ξ R) ?_ ?_
    · refine IntegrableOn.of_bound hBfin
        ((hhm.mul (aestronglyMeasurable_const.sub hqm)).mul hc1.aestronglyMeasurable)
        (A * 2 * M₁) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      have hq := abs_le.mp (hbd x hx).2
      have hq1 : |1 - q x| ≤ 2 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
      rw [norm_mul (h x * (1 - q x)), norm_mul (h x), Real.norm_eq_abs (h x),
        Real.norm_eq_abs (1 - q x)]
      exact mul_le_mul (mul_le_mul (hbd x hx).1 hq1 (abs_nonneg _) (hA x hx)) (hM₁ x hx)
        (norm_nonneg _) (mul_nonneg (hA x hx) zero_le_two)
    · intro x hx
      simp [(hout x hx).2]
  have hT3 : Integrable (fun x ↦ φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x)) μ := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall ξ R) ?_ ?_
    · exact hgi.bdd_mul hc0.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_closedBall hM₀)
    · intro x hx
      simp [(hout x hx).1]
  have hT4 : Integrable (fun x ↦ φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x + h x • H x)) μ := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall ξ R) ?_ ?_
    · exact hGi.bdd_mul hc0.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_closedBall hM₀)
    · intro x hx
      simp [(hout x hx).1]
  have hL : (fun x ↦ h x * ((n : ℝ) * φ (‖x - ξ‖ / τ) +
          ‖x - ξ‖ * deriv (fun t ↦ φ (t / τ)) ‖x - ξ‖ * (1 - q x)) +
        φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x)) =
      fun x ↦ (n : ℝ) * (h x * φ (‖x - ξ‖ / τ)) +
        h x * (1 - q x) * (‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ)) +
        φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x) := by
    funext x
    rw [hchain]
    ring
  have hQ : (fun x ↦ h x * φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (H x)) =
      fun x ↦ φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x + h x • H x) -
        φ (‖x - ξ‖ / τ) * inner ℝ (x - ξ) (g x) := by
    funext x
    rw [inner_add_right, real_inner_smul_right]
    ring
  have hT12 : Integrable (fun x ↦ (n : ℝ) * (h x * φ (‖x - ξ‖ / τ)) +
      h x * (1 - q x) * (‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ))) μ :=
    (hT1.const_mul (n : ℝ)).add hT2
  rw [hLU, hQU, hL, hQ, integral_add hT12 hT3, integral_add (hT1.const_mul (n : ℝ)) hT2,
    integral_const_mul, integral_sub hT4 hT3] at hRFV
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem weightedRadialField_isTestField : ∀ (U : Set (E)) (h : E → ℝ) (γ : ℝ → ℝ) (ξ : E) (a b : ℝ), IsOpen U → ContDiffOn ℝ 1 h U → ContDiff ℝ 1 γ → 0 < a → (∀ t, t ≤ a → γ t = γ 0) → (∀ t, b ≤ t → γ t = 0) → tsupport h ∩ closedBall ξ b ⊆ U → ContDiff ℝ 1 (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ∧ HasCompactSupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ∧ tsupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ⊆ U := by
  intro U h γ ξ a b hU hh hγ ha hγa hγb hKU
  have hK : IsCompact (tsupport h ∩ closedBall ξ b) :=
    (isCompact_closedBall ξ b).inter_left (isClosed_tsupport h)
  have hzero : ∀ x, x ∉ tsupport h ∩ closedBall ξ b → (h x * γ ‖x - ξ‖) • (x - ξ) = 0 := by
    intro x hx
    by_cases hxh : x ∈ tsupport h
    · have hxb : b < ‖x - ξ‖ := by
        rw [← dist_eq_norm, ← not_le, ← mem_closedBall]
        exact fun hb ↦ hx ⟨hxh, hb⟩
      rw [hγb _ hxb.le, mul_zero, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hxh, zero_mul, zero_smul]
  have hsupp : tsupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ⊆ tsupport h ∩ closedBall ξ b :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hzero x hxK)) hK.isClosed
  refine ⟨?_, HasCompactSupport.intro hK hzero, hsupp.trans hKU⟩
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hx₀ : x₀ ∈ tsupport h ∩ closedBall ξ b
  · have hh₀ : ContDiffAt ℝ 1 h x₀ := hh.contDiffAt (hU.mem_nhds (hKU hx₀))
    have hγ₀ : ContDiffAt ℝ 1 (fun x ↦ γ ‖x - ξ‖) x₀ := by
      by_cases hξ : x₀ = ξ
      · subst hξ
        refine (contDiffAt_const (c := γ 0)).congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds x₀ ha] with x hx
        rw [mem_ball, dist_eq_norm] at hx
        exact hγa _ hx.le
      · have hr : ContDiffAt ℝ 1 (fun x ↦ ‖x - ξ‖) x₀ :=
          (contDiffAt_norm ℝ (sub_ne_zero.mpr hξ)).comp x₀ (contDiffAt_id.sub contDiffAt_const)
        exact hγ.contDiffAt.comp x₀ hr
    exact (hh₀.mul hγ₀).smul (contDiffAt_id.sub contDiffAt_const)
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx₀] with x hx
    exact hzero x hx

private theorem integral_tangentialDivergence_eq_firstVariation
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {X : E → E} (hX : ContDiff ℝ 1 X) :
    ∫ x, tangentialDivergence X x (P x) ∂V.weight = V.toVarifold.firstVariation X := by
  have hφ : AEMeasurable (fun x ↦ (x, P x)) V.weight := measurable_id.aemeasurable.prodMk hP.1
  change _ = ∫ z, tangentialDivergence X z.1 z.2 ∂V.toMeasure
  rw [hP.2.1, integral_map hφ (continuous_tangentialDivergence hX).aestronglyMeasurable]

private theorem integral_weighted_radial_firstVariation (V : RectifiableVarifold (E := E) n)
    {M : Set E} {P : E → Grassmannian n E} (hP : V.HasAETangentPlane M P)
    {U : Set E} {H : E → E} {h : E → ℝ} {γ : ℝ → ℝ} {ξ : E}
    (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H)
    (hh : ContDiffOn ℝ 1 h U) (hγ : ContDiff ℝ 1 γ)
    (hX : ContDiff ℝ 1 (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ∧
      HasCompactSupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ∧
      tsupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ⊆ U) :
    ∫ x in U, (h x * ((n : ℝ) * γ ‖x - ξ‖ + ‖x - ξ‖ * deriv γ ‖x - ξ‖ *
        (1 - ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)) +
        γ ‖x - ξ‖ * inner ℝ (x - ξ) ((P x).starProjection (gradient h x))) ∂V.weight =
      -∫ x in U, h x * γ ‖x - ξ‖ * inner ℝ (x - ξ) (H x) ∂V.weight := by
  have hout : ∀ x ∉ U, x ∉ tsupport fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ) :=
    fun x hxU hx ↦ hxU (hX.2.2 hx)
  have hX0 : ∀ x ∉ U, (h x * γ ‖x - ξ‖) • (x - ξ) = 0 :=
    fun x hxU ↦ image_eq_zero_of_notMem_tsupport
      (f := fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) (hout x hxU)
  calc _ = ∫ x in U, tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) x (P x)
        ∂V.weight := by
        refine setIntegral_congr_fun hU.measurableSet fun x hxU ↦ ?_
        exact (tangentialDivergence_weighted_radial_field h γ ξ x (P x)
          (hh.differentiableOn_one.differentiableAt (hU.mem_nhds hxU)) hγ).symm
    _ = ∫ x, tangentialDivergence (fun y ↦ (h y * γ ‖y - ξ‖) • (y - ξ)) x (P x) ∂V.weight :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
          rw [tangentialDivergence, fderiv_of_notMem_tsupport ℝ (hout x hxU)]
          simp
    _ = -∫ x, inner ℝ ((h x * γ ‖x - ξ‖) • (x - ξ)) (H x) ∂V.weight := by
        rw [integral_tangentialDivergence_eq_firstVariation V hP hX.1]
        exact hH.2 ⟨fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ), hX.1, hX.2.1, hX.2.2⟩
    _ = _ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hxU ↦ ?_]
        · simp_rw [real_inner_smul_left]
        · rw [hX0 x hxU, inner_zero_left]

private theorem exists_radius_cutoff_identity : ∀ (μ : Measure E) (P : E → Grassmannian n E)
    (U : Set E) (H : E → E) (h : E → ℝ) (ξ : E) (ρ : ℝ),
    IsFiniteMeasureOnCompacts μ → AEStronglyMeasurable (fun x ↦ (P x).starProjection) μ →
    IsOpen U → LocallyIntegrableOn H U μ → ContDiffOn ℝ 1 h U →
    tsupport h ∩ closedBall ξ ρ ⊆ U → 0 < ρ →
    (∀ γ : ℝ → ℝ, ContDiff ℝ 1 γ →
      (ContDiff ℝ 1 (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ∧
        HasCompactSupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ∧
        tsupport (fun x ↦ (h x * γ ‖x - ξ‖) • (x - ξ)) ⊆ U) →
      ∫ x in U, (h x * ((n : ℝ) * γ ‖x - ξ‖ + ‖x - ξ‖ * deriv γ ‖x - ξ‖ *
          (1 - ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)) +
          γ ‖x - ξ‖ * inner ℝ (x - ξ) ((P x).starProjection (gradient h x))) ∂μ =
        -∫ x in U, h x * γ ‖x - ξ‖ * inner ℝ (x - ξ) (H x) ∂μ) →
    ∃ R A : ℝ, ρ < R ∧ AEStronglyMeasurable h (μ.restrict (closedBall ξ R)) ∧
      AEStronglyMeasurable (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)
        (μ.restrict (closedBall ξ R)) ∧
      (∀ x ∈ closedBall ξ R,
        |h x| ≤ A ∧ |‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2| ≤ 1) ∧
      IntegrableOn (fun x ↦ inner ℝ (x - ξ) ((P x).starProjection (gradient h x) + h x • H x))
        (closedBall ξ R) μ ∧
      ∀ (ε : ℝ) (φ : ℝ → ℝ), 0 < ε → (1 + ε) * ρ < R → ContDiff ℝ 1 φ →
        (∀ t, t ≤ 1 → φ t = 1) → (∀ t, 1 + ε ≤ t → φ t = 0) → ∀ τ, 0 < τ → τ ≤ ρ →
        (n : ℝ) * ∫ x, h x * φ (‖x - ξ‖ / τ) ∂μ +
          ∫ x, h x * (1 - ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2) *
            (‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ)) ∂μ +
          ∫ x, φ (‖x - ξ‖ / τ) *
            inner ℝ (x - ξ) ((P x).starProjection (gradient h x) + h x • H x) ∂μ = 0 := by
  intro μ P U H h ξ ρ hfin hP hU hH hh hsupp hρ hRFV
  obtain ⟨R, A, hρR, hsuppR, hhm, hqm, hbd, hI1, hG⟩ :=
    exists_radius_weightedMonotonicity_data μ P U H h ξ ρ hfin hP hU hH hh hsupp hρ
  refine ⟨R, A, hρR, hhm, hqm, hbd, hG, ?_⟩
  intro ε φ hε hεR hφ h1 h0 τ hτ hτρ
  have hcR : (1 + ε) * τ ≤ R := (mul_le_mul_of_nonneg_left hτρ (by linarith)).trans hεR.le
  have hγ : ContDiff ℝ 1 (fun t : ℝ ↦ φ (t / τ)) := hφ.comp (contDiff_id.div_const τ)
  have hX := weightedRadialField_isTestField U h (fun t ↦ φ (t / τ)) ξ τ ((1 + ε) * τ)
      hU hh hγ hτ
      (fun t ht ↦ by
        show φ (t / τ) = φ (0 / τ)
        rw [h1 _ ((div_le_one₀ hτ).2 ht), zero_div, h1 0 zero_le_one])
      (fun t ht ↦ h0 _ ((le_div_iff₀ hτ).2 ht))
      ((Set.inter_subset_inter_right _ (closedBall_subset_closedBall hcR)).trans hsuppR)
  have hg0 : ∀ x, x ∉ tsupport h → (P x).starProjection (gradient h x) = 0 := fun x hx ↦ by
    simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
  exact integral_cutoff_identity n μ U h
    (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)
    (fun x ↦ (P x).starProjection (gradient h x)) H φ ξ (1 + ε) τ R A hfin hsuppR hg0 hhm hqm
    hbd hI1 hG hφ h0 hτ hcR (hRFV _ hγ hX)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuousOn_integral_radialCutoff : ∀ (μ : Measure (E)) (g : E → ℝ) (ψ : ℝ → ℝ) (ξ : E) (c σ ρ R : ℝ), 0 < σ → 0 < c → c * ρ < R → IntegrableOn g (closedBall ξ R) μ → Continuous ψ → (∀ t, c < t → ψ t = 0) → ContinuousOn (fun τ ↦ ∫ x, g x * ψ (‖x - ξ‖ / τ) ∂μ) (Icc σ ρ) := by
  intro μ g ψ ξ c σ ρ R hσ hc hcρ hg hψ hψ0
  have hτ : ∀ τ ∈ Icc σ ρ, 0 < τ ∧ c * τ < R := fun τ hτ ↦
    ⟨hσ.trans_le hτ.1, (mul_le_mul_of_nonneg_left hτ.2 hc.le).trans_lt hcρ⟩
  have hvan : ∀ τ ∈ Icc σ ρ, ∀ x ∉ closedBall ξ R, ψ (‖x - ξ‖ / τ) = 0 := by
    intro τ hτσ x hx
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    exact hψ0 _ ((lt_div_iff₀ (hτ τ hτσ).1).2 ((hτ τ hτσ).2.trans hx))
  have hF : ∀ τ ∈ Icc σ ρ, ∀ x,
      (closedBall ξ R).indicator g x * ψ (‖x - ξ‖ / τ) = g x * ψ (‖x - ξ‖ / τ) := by
    intro τ hτσ x
    by_cases hx : x ∈ closedBall ξ R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hvan τ hτσ x hx, mul_zero, mul_zero]
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc : IsCompact (Icc 0 (R / σ))).exists_bound_of_continuousOn hψ.continuousOn
  have hgi : Integrable ((closedBall ξ R).indicator g) μ :=
    hg.integrable_indicator measurableSet_closedBall
  have hbi : Integrable ((closedBall ξ R).indicator fun x ↦ M * ‖g x‖) μ :=
    IntegrableOn.integrable_indicator (hg.norm.const_mul M) measurableSet_closedBall
  refine continuousOn_of_dominated (fun τ hτσ ↦ ?_) (fun τ hτσ ↦ ?_) hbi ?_
  · exact (hgi.aestronglyMeasurable.mul
      (hψ.comp ((continuous_id.sub continuous_const).norm.div_const τ)).aestronglyMeasurable).congr
      (Eventually.of_forall (hF τ hτσ))
  · filter_upwards with x
    by_cases hx : x ∈ closedBall ξ R
    · have hxR : ‖x - ξ‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hx
      have hτ0 := (hτ τ hτσ).1
      have hs : ‖x - ξ‖ / τ ∈ Icc 0 (R / σ) :=
        ⟨div_nonneg (norm_nonneg _) hτ0.le,
          calc ‖x - ξ‖ / τ ≤ R / τ := div_le_div_of_nonneg_right hxR hτ0.le
            _ ≤ R / σ := div_le_div_of_nonneg_left ((norm_nonneg _).trans hxR) hσ hτσ.1⟩
      rw [indicator_of_mem hx, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _ hs) (norm_nonneg _)
    · simp [indicator_of_notMem hx, hvan τ hτσ x hx]
  · filter_upwards with x
    exact continuousOn_const.mul (hψ.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun τ hτσ ↦ (hτ τ hτσ).1.ne'))

private theorem integral_radialKernel_swap : ∀ (k : ℕ) (μ : Measure (E)) (w : E → ℝ) (χ : ℝ → ℝ) (ξ : E) (c σ ρ R A : ℝ), IsFiniteMeasureOnCompacts μ → 0 < σ → 0 < c → c * ρ < R → AEStronglyMeasurable w (μ.restrict (closedBall ξ R)) → (∀ x ∈ closedBall ξ R, |w x| ≤ A) → Continuous χ → (∀ t, c < t → χ t = 0) → ∫ τ in Ioc σ ρ, (∫ x, w x * (-(‖x - ξ‖ / τ ^ 2) * χ (‖x - ξ‖ / τ)) ∂μ) / τ ^ k = ∫ x, w x * (∫ τ in Ioc σ ρ, -(‖x - ξ‖ / τ ^ 2) * χ (‖x - ξ‖ / τ) / τ ^ k) ∂μ := by
  intro k μ w χ ξ c σ ρ R A hμ hσ hc hcρ hw hwA hχ hχ0
  have hvan : ∀ τ ∈ Ioc σ ρ, ∀ x ∉ closedBall ξ R, χ (‖x - ξ‖ / τ) = 0 := by
    intro τ hτ x hx
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    exact hχ0 _ ((lt_div_iff₀ (hσ.trans hτ.1)).2
      ((mul_le_mul_of_nonneg_left hτ.2 hc.le).trans_lt (hcρ.trans hx)))
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc : IsCompact (Icc 0 (R / σ))).exists_bound_of_continuousOn hχ.continuousOn
  have hL : ∫ τ in Ioc σ ρ, (∫ x, w x * (-(‖x - ξ‖ / τ ^ 2) * χ (‖x - ξ‖ / τ)) ∂μ) / τ ^ k =
      ∫ τ in Ioc σ ρ, ∫ x, (closedBall ξ R).indicator w x *
        (-(‖x - ξ‖ / τ ^ 2) * χ (‖x - ξ‖ / τ) / τ ^ k) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedBall ξ R
    · simp only [indicator_of_mem hx]
      ring
    · simp only [indicator_of_notMem hx, hvan τ hτ x hx]
      ring
  have hR : ∫ x, (∫ τ in Ioc σ ρ, (closedBall ξ R).indicator w x *
        (-(‖x - ξ‖ / τ ^ 2) * χ (‖x - ξ‖ / τ) / τ ^ k)) ∂μ =
      ∫ x, w x * (∫ τ in Ioc σ ρ, -(‖x - ξ‖ / τ ^ 2) * χ (‖x - ξ‖ / τ) / τ ^ k) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    by_cases hx : x ∈ closedBall ξ R
    · rw [indicator_of_mem hx]
    · have h0 : ∫ τ in Ioc σ ρ, -(‖x - ξ‖ / τ ^ 2) * χ (‖x - ξ‖ / τ) / τ ^ k = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by rw [hvan τ hτ x hx, mul_zero, zero_div]
      rw [indicator_of_notMem hx, h0, zero_mul, mul_zero]
  have hμB : μ (closedBall ξ R) < ⊤ := (isCompact_closedBall ξ R).measure_lt_top
  have hg : Integrable ((closedBall ξ R).indicator fun _ ↦ A * (R / σ ^ 2 * M / σ ^ k)) μ :=
    (integrableOn_const hμB.ne).integrable_indicator measurableSet_closedBall
  have hint : Integrable (Function.uncurry fun τ x ↦ (closedBall ξ R).indicator w x *
      (-(‖x - ξ‖ / τ ^ 2) * χ (‖x - ξ‖ / τ) / τ ^ k)) ((volume.restrict (Ioc σ ρ)).prod μ) := by
    refine (hg.comp_snd (volume.restrict (Ioc σ ρ))).mono' ?_ ?_
    · have hr : Measurable fun p : ℝ × E ↦ ‖p.2 - ξ‖ := (measurable_snd.sub_const ξ).norm
      exact ((aestronglyMeasurable_indicator_iff measurableSet_closedBall).2 hw).comp_snd.mul
        (((hr.div (measurable_fst.pow_const 2)).neg.mul
          (hχ.measurable.comp (hr.div measurable_fst))).div
            (measurable_fst.pow_const k)).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      rintro ⟨τ, x⟩ hτ
      have hστ : σ < τ := hτ.1
      have hτ0 : 0 < τ := hσ.trans hστ
      simp only [Function.uncurry_apply_pair]
      by_cases hx : x ∈ closedBall ξ R
      · have hxR : ‖x - ξ‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hx
        have hR0 : 0 ≤ R := (norm_nonneg _).trans hxR
        have hA0 : 0 ≤ A := (abs_nonneg _).trans (hwA x hx)
        have hs : ‖x - ξ‖ / τ ∈ Icc 0 (R / σ) :=
          ⟨by positivity, (div_le_div_of_nonneg_right hxR hτ0.le).trans
            (div_le_div_of_nonneg_left hR0 hσ hστ.le)⟩
        have hχM : |χ (‖x - ξ‖ / τ)| ≤ M := by rw [← Real.norm_eq_abs]; exact hM _ hs
        have hM0 : 0 ≤ M := (abs_nonneg _).trans hχM
        have h1 : ‖x - ξ‖ / τ ^ 2 ≤ R / σ ^ 2 :=
          (div_le_div_of_nonneg_right hxR (by positivity)).trans
            (div_le_div_of_nonneg_left hR0 (by positivity) (pow_le_pow_left₀ hσ.le hστ.le 2))
        have h2 : ‖x - ξ‖ / τ ^ 2 * |χ (‖x - ξ‖ / τ)| / τ ^ k ≤ R / σ ^ 2 * M / σ ^ k :=
          div_le_div₀ (by positivity) (mul_le_mul h1 hχM (abs_nonneg _) (by positivity))
            (by positivity) (pow_le_pow_left₀ hσ.le hστ.le k)
        simp only [indicator_of_mem hx, norm_mul, norm_div, norm_neg, norm_pow, Real.norm_eq_abs,
          abs_norm, abs_of_pos hτ0]
        exact mul_le_mul (hwA x hx) h2 (by positivity) hA0
      · simp only [indicator_of_notMem hx, zero_mul, norm_zero, le_refl]
  exact hL.trans ((integral_integral_swap hint).trans hR)

private theorem scaled_integral_eq_of_hasDerivAt : ∀ (n : ℕ) (I I₁ J₁ L : ℝ → ℝ) (σ ρ : ℝ), 0 < σ → σ ≤ ρ → (∀ τ ∈ Icc σ ρ, HasDerivAt I (I₁ τ) τ) → (∀ τ ∈ Icc σ ρ, (n : ℝ) * I τ - τ * I₁ τ + τ * J₁ τ + L τ = 0) → ContinuousOn J₁ (Icc σ ρ) → ContinuousOn L (Icc σ ρ) → I ρ / ρ ^ n - I σ / σ ^ n = (∫ τ in Ioc σ ρ, J₁ τ / τ ^ n) + ∫ τ in Ioc σ ρ, L τ / τ ^ (n + 1) := by
  intro n I I₁ J₁ L σ ρ hσ hσρ hI hE hJ hL
  have hpos : ∀ τ ∈ Icc σ ρ, 0 < τ := fun τ hτ ↦ hσ.trans_le hτ.1
  have hderiv : ∀ τ ∈ uIcc σ ρ,
      HasDerivAt (fun t ↦ I t / t ^ n) (J₁ τ / τ ^ n + L τ / τ ^ (n + 1)) τ := by
    intro τ hτ
    rw [uIcc_of_le hσρ] at hτ
    have hτ0 : τ ≠ 0 := (hpos τ hτ).ne'
    have hEτ := hE τ hτ
    convert (hI τ hτ).fun_div (hasDerivAt_pow n τ) (pow_ne_zero n hτ0) using 1
    rcases n with _ | m
    · have h₁ : τ ^ 0 ≠ 0 := pow_ne_zero _ hτ0
      have h₂ : τ ^ (0 + 1) ≠ 0 := pow_ne_zero _ hτ0
      rw [div_add_div _ _ h₁ h₂, div_eq_div_iff (mul_ne_zero h₁ h₂) (pow_ne_zero 2 h₁)]
      push_cast at hEτ ⊢
      linear_combination hEτ
    · rw [Nat.add_sub_cancel]
      have h₁ : τ ^ (m + 1) ≠ 0 := pow_ne_zero _ hτ0
      have h₂ : τ ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ hτ0
      rw [div_add_div _ _ h₁ h₂, div_eq_div_iff (mul_ne_zero h₁ h₂) (pow_ne_zero 2 h₁)]
      push_cast at hEτ ⊢
      linear_combination τ ^ (3 * m + 3) * hEτ
  have hc₁ : ContinuousOn (fun τ ↦ J₁ τ / τ ^ n) (Icc σ ρ) :=
    hJ.div₀ (continuousOn_pow n) fun τ hτ ↦ pow_ne_zero n (hpos τ hτ).ne'
  have hc₂ : ContinuousOn (fun τ ↦ L τ / τ ^ (n + 1)) (Icc σ ρ) :=
    hL.div₀ (continuousOn_pow (n + 1)) fun τ hτ ↦ pow_ne_zero (n + 1) (hpos τ hτ).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc₁.fun_add hc₂).intervalIntegrable_of_Icc hσρ)
  rw [intervalIntegral.integral_of_le hσρ,
    integral_add (hc₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hc₂.integrableOn_Icc.mono_set Ioc_subset_Icc_self)] at hftc
  exact hftc.symm

private theorem hasDerivAt_integral_radialCutoff : ∀ (μ : Measure (E)) (f : E → ℝ) (φ : ℝ → ℝ) (ξ : E) (c R A τ : ℝ), IsFiniteMeasureOnCompacts μ → ContDiff ℝ 1 φ → (∀ t, c ≤ t → φ t = 0) → 0 < c → 0 < τ → c * τ < R → AEStronglyMeasurable f (μ.restrict (closedBall ξ R)) → (∀ x ∈ closedBall ξ R, |f x| ≤ A) → Integrable (fun x ↦ f x * φ (‖x - ξ‖ / τ)) μ ∧ Integrable (fun x ↦ f x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ))) μ ∧ HasDerivAt (fun t ↦ ∫ x, f x * φ (‖x - ξ‖ / t) ∂μ) (∫ x, f x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ)) ∂μ) τ := by
  intro μ f φ ξ c R A τ hμ hφ hφc hc hτ hcτR hf hfA
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ' : ∀ s, c < s → deriv φ s = 0 := by
    intro s hs
    have h : φ =ᶠ[𝓝 s] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun u hu ↦ hφc u (le_of_lt hu)
    rw [h.deriv_eq, deriv_const]
  have hR : 0 < R := lt_trans (mul_pos hc hτ) hcτR
  have hBm : MeasurableSet (closedBall ξ R) := measurableSet_closedBall
  have hBμ : μ (closedBall ξ R) < ⊤ := (isCompact_closedBall ξ R).measure_lt_top
  have hA : 0 ≤ A := (abs_nonneg _).trans (hfA ξ (mem_closedBall_self hR.le))
  have hτN : τ ∈ Ioo (τ / 2) (R / c) := ⟨by linarith, by rw [lt_div_iff₀ hc]; linarith⟩
  have hNnhds : Ioo (τ / 2) (R / c) ∈ 𝓝 τ := Ioo_mem_nhds hτN.1 hτN.2
  have hNpos : ∀ t ∈ Ioo (τ / 2) (R / c), 0 < t := fun t ht ↦ by linarith [ht.1]
  have hout : ∀ t ∈ Ioo (τ / 2) (R / c), ∀ x, x ∉ closedBall ξ R → c < ‖x - ξ‖ / t := by
    intro t ht x hx
    have ht0 : 0 < t := hNpos t ht
    have hctR : t * c < R := (lt_div_iff₀ hc).1 ht.2
    have hxR : R < ‖x - ξ‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hx
      exact hx
    rw [lt_div_iff₀ ht0]
    linarith
  have hin : ∀ t ∈ Ioo (τ / 2) (R / c), ∀ x ∈ closedBall ξ R,
      ‖x - ξ‖ / t ∈ Icc 0 (2 * R / τ) ∧ ‖x - ξ‖ / t ^ 2 ≤ 4 * R / τ ^ 2 := by
    intro t ht x hx
    have ht0 : 0 < t := hNpos t ht
    have hxR : ‖x - ξ‖ ≤ R := by
      rw [mem_closedBall, dist_eq_norm] at hx
      exact hx
    have h2t : τ < 2 * t := by linarith [ht.1]
    have hr : 0 ≤ ‖x - ξ‖ := norm_nonneg _
    refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_div_iff₀ ht0 hτ]
      nlinarith
    · have h1 : ‖x - ξ‖ * τ ^ 2 ≤ R * τ ^ 2 := mul_le_mul_of_nonneg_right hxR (sq_nonneg τ)
      have h2 : τ ^ 2 ≤ 4 * t ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * R / τ)).exists_bound_of_continuousOn
    hφd.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * R / τ)).exists_bound_of_continuousOn
    hφ'c.continuousOn
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, by positivity⟩)
  have hmeas : ∀ h : E → ℝ, Continuous h → (∀ x, x ∉ closedBall ξ R → h x = 0) →
      AEStronglyMeasurable (fun x ↦ f x * h x) μ := by
    intro h hcont h0
    have heq : (fun x ↦ f x * h x) = (closedBall ξ R).indicator (fun x ↦ f x * h x) := by
      funext x
      by_cases hx : x ∈ closedBall ξ R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, h0 x hx, mul_zero]
    rw [heq, aestronglyMeasurable_indicator_iff hBm]
    exact hf.fun_mul hcont.aestronglyMeasurable
  have hptw : ∀ (h : E → ℝ) (C : ℝ), (∀ x, x ∉ closedBall ξ R → h x = 0) →
      (∀ x ∈ closedBall ξ R, |h x| ≤ C) →
      ∀ x, ‖f x * h x‖ ≤ (closedBall ξ R).indicator (fun _ ↦ A * C) x := by
    intro h C h0 hC x
    by_cases hx : x ∈ closedBall ξ R
    · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hfA x hx) (hC x hx) (abs_nonneg _) hA
    · rw [Set.indicator_of_notMem hx, h0 x hx, mul_zero, norm_zero]
  have hind : ∀ C : ℝ, Integrable ((closedBall ξ R).indicator fun _ ↦ C) μ := fun C ↦
    (integrable_indicator_iff hBm).2 (integrableOn_const hBμ.ne)
  have hcr : ∀ t : ℝ, Continuous fun x : E ↦ ‖x - ξ‖ / t := fun t ↦
    (continuous_id.sub continuous_const).norm.div_const t
  have hF_meas : ∀ᶠ t in 𝓝 τ, AEStronglyMeasurable (fun x ↦ f x * φ (‖x - ξ‖ / t)) μ :=
    Filter.eventually_of_mem hNnhds fun t ht ↦
      hmeas _ (hφd.continuous.comp (hcr t)) fun x hx ↦ hφc _ (hout t ht x hx).le
  have hF_int : Integrable (fun x ↦ f x * φ (‖x - ξ‖ / τ)) μ :=
    (hind (A * M₀)).mono' (hmeas _ (hφd.continuous.comp (hcr τ))
      fun x hx ↦ hφc _ (hout τ hτN x hx).le)
      (ae_of_all _ (hptw (fun x ↦ φ (‖x - ξ‖ / τ)) M₀ (fun x hx ↦ hφc _ (hout τ hτN x hx).le)
        fun x hx ↦ by simpa only [Real.norm_eq_abs] using hM₀ _ (hin τ hτN x hx).1))
  have hF'0 : ∀ t ∈ Ioo (τ / 2) (R / c), ∀ x, x ∉ closedBall ξ R →
      -(‖x - ξ‖ / t ^ 2) * deriv φ (‖x - ξ‖ / t) = 0 := fun t ht x hx ↦ by
    rw [hφ' _ (hout t ht x hx), mul_zero]
  have hF'C : ∀ t ∈ Ioo (τ / 2) (R / c), ∀ x ∈ closedBall ξ R,
      |-(‖x - ξ‖ / t ^ 2) * deriv φ (‖x - ξ‖ / t)| ≤ 4 * R / τ ^ 2 * M₁ := by
    intro t ht x hx
    have ht0 : 0 < t := hNpos t ht
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x - ξ‖ / t ^ 2)]
    have h := hM₁ _ (hin t ht x hx).1
    rw [Real.norm_eq_abs] at h
    exact mul_le_mul (hin t ht x hx).2 h (abs_nonneg _) (by positivity)
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ f x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ))) μ :=
    hmeas _ ((hcr (τ ^ 2)).neg.mul (hφ'c.comp (hcr τ))) (hF'0 τ hτN)
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (τ / 2) (R / c),
      ‖f x * (-(‖x - ξ‖ / t ^ 2) * deriv φ (‖x - ξ‖ / t))‖ ≤
        (closedBall ξ R).indicator (fun _ ↦ A * (4 * R / τ ^ 2 * M₁)) x :=
    ae_of_all _ fun x t ht ↦
      hptw (fun x ↦ -(‖x - ξ‖ / t ^ 2) * deriv φ (‖x - ξ‖ / t)) _ (hF'0 t ht) (hF'C t ht) x
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (τ / 2) (R / c),
      HasDerivAt (fun t ↦ f x * φ (‖x - ξ‖ / t))
        (f x * (-(‖x - ξ‖ / t ^ 2) * deriv φ (‖x - ξ‖ / t))) t := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have ht0 : t ≠ 0 := (hNpos t ht).ne'
    have h1 : HasDerivAt (fun t ↦ ‖x - ξ‖ / t) (-(‖x - ξ‖ / t ^ 2)) t := by
      have h := (hasDerivAt_inv ht0).const_mul ‖x - ξ‖
      convert h using 1
      · funext y
        rw [div_eq_mul_inv]
      · rw [div_eq_mul_inv, mul_neg]
    have h2 := ((hφd (‖x - ξ‖ / t)).hasDerivAt.comp t h1).const_mul (f x)
    convert h2 using 1
    · rfl
    · ring
  obtain ⟨hint', hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hNnhds hF_meas
    hF_int hF'_meas h_bound (hind _) h_diff
  exact ⟨hF_int, hint', hderiv⟩

private theorem exists_cutoff_seq : ∀ (a : ℝ), 0 < a → ∃ (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ),
    Tendsto ε atTop (𝓝 0) ∧ ∀ m, 0 < ε m ∧ ε m < a ∧ ContDiff ℝ 1 (φ m) ∧ Antitone (φ m) ∧
      (∀ t, t ≤ 1 → φ m t = 1) ∧ (∀ t, 1 + ε m ≤ t → φ m t = 0) ∧
      (∀ t, 0 ≤ φ m t ∧ φ m t ≤ 1) := by
  intro a ha
  refine ⟨fun m ↦ monotonicityCutoff (a / ((m : ℝ) + 2)), fun m ↦ a / ((m : ℝ) + 2), ?_,
    fun m ↦ ?_⟩
  · exact (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop).const_div_atTop a
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hε : 0 < a / ((m : ℝ) + 2) := div_pos ha hm
  refine ⟨hε, ?_, contDiff_monotonicityCutoff _, monotonicityCutoff_antitone hε,
    fun t ht ↦ monotonicityCutoff_one hε ht, fun t ht ↦ monotonicityCutoff_zero hε ht,
    fun t ↦ monotonicityCutoff_mem_Icc _ t⟩
  rw [div_lt_iff₀ hm]
  nlinarith [mul_pos ha (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem tendsto_integral_radialCutoff : ∀ (μ : Measure (E)) (f : E → ℝ) (ξ : E) (t R : ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ), 0 < t → IntegrableOn f (closedBall ξ R) μ → Tendsto ε atTop (𝓝 0) → (∀ m, (1 + ε m) * t ≤ R) → (∀ m, Measurable (φ m)) → (∀ m s, 0 ≤ φ m s ∧ φ m s ≤ 1) → (∀ m s, s ≤ 1 → φ m s = 1) → (∀ m s, 1 + ε m ≤ s → φ m s = 0) → Tendsto (fun m ↦ ∫ x, φ m (‖x - ξ‖ / t) * f x ∂μ) atTop (𝓝 (∫ x in closedBall ξ t, f x ∂μ)) := by
  intro μ f ξ t R φ ε ht hf hε hR hφm hφ01 hφ1 hφ0
  have hoff : ∀ m x, x ∉ closedBall ξ R → φ m (‖x - ξ‖ / t) = 0 := by
    intro m x hx
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    exact hφ0 m _ ((le_div_iff₀ ht).2 ((hR m).trans hx.le))
  have hind : ∀ m, (fun x ↦ φ m (‖x - ξ‖ / t) * f x) =
      (closedBall ξ R).indicator (fun x ↦ φ m (‖x - ξ‖ / t) * f x) := by
    intro m
    funext x
    by_cases hx : x ∈ closedBall ξ R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hoff m x hx, zero_mul]
  have hmeas : ∀ m, AEStronglyMeasurable (fun x ↦ φ m (‖x - ξ‖ / t) * f x) μ := by
    intro m
    rw [hind m, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
    have hc : Measurable (fun x : E ↦ φ m (‖x - ξ‖ / t)) :=
      (hφm m).comp ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const t).measurable
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hbound : ∀ m, ∀ᵐ x ∂μ,
      ‖φ m (‖x - ξ‖ / t) * f x‖ ≤ (closedBall ξ R).indicator (fun x ↦ ‖f x‖) x := by
    intro m
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ closedBall ξ R
    · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (hφ01 m _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ01 m _).2
    · rw [indicator_of_notMem hx, hoff m x hx, zero_mul, norm_zero]
  have hbi : Integrable ((closedBall ξ R).indicator (fun x ↦ ‖f x‖)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2 hf.norm
  have hlim : ∀ x, Tendsto (fun m ↦ φ m (‖x - ξ‖ / t) * f x) atTop
      (𝓝 ((closedBall ξ t).indicator f x)) := by
    intro x
    by_cases hx : x ∈ closedBall ξ t
    · rw [indicator_of_mem hx]
      have hle : ‖x - ξ‖ / t ≤ 1 := by
        rw [div_le_one ht, ← dist_eq_norm]
        exact hx
      simp only [hφ1 _ _ hle, one_mul]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem hx]
      rw [mem_closedBall, dist_eq_norm, not_le] at hx
      have hδ : 0 < ‖x - ξ‖ / t - 1 := by
        rw [sub_pos, one_lt_div ht]
        exact hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε.eventually (gt_mem_nhds hδ)] with m hm
      rw [hφ0 m _ (by linarith), zero_mul]
  have h := tendsto_integral_of_dominated_convergence _ hmeas hbi hbound
    (Filter.Eventually.of_forall hlim)
  rwa [integral_indicator measurableSet_closedBall] at h

private theorem radialKernel_limit : ∀ (n : ℕ) (σ ρ : ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ), 0 < σ → σ ≤ ρ → Tendsto ε atTop (𝓝 0) → (∀ m, 0 < ε m ∧ ε m ≤ 1) → (∀ m, Antitone (φ m)) → (∀ m t, t ≤ 1 → φ m t = 1) → (∀ m t, 1 + ε m ≤ t → φ m t = 0) → (∀ m s, 0 < s → (φ m (s / ρ) - φ m (s / σ)) / s ^ n ≤ ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n ∧ ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n ≤ (1 + ε m) ^ n * ((φ m (s / ρ) - φ m (s / σ)) / s ^ n)) → (∀ m, Measurable (fun s ↦ ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n)) ∧ (∀ m s, 0 ≤ s → |∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n| ≤ 2 ^ n / σ ^ n) ∧ (∀ m s, (1 + ε m) * ρ < s → ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n = 0) ∧ (∀ s, 0 ≤ s → Tendsto (fun m ↦ ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n) atTop (𝓝 ((Ioc σ ρ).indicator (fun s ↦ (s ^ n)⁻¹) s))) := by
  intro n σ ρ φ ε hσ hσρ hε hε01 hanti hone hzero hbd
  have hρ : 0 < ρ := hσ.trans_le hσρ
  have hφ1 : ∀ m t, φ m t ≤ 1 := fun m t ↦
    (hanti m (min_le_left t 1)).trans_eq (hone m _ (min_le_right t 1))
  have hφ0 : ∀ m t, 0 ≤ φ m t := fun m t ↦
    (hzero m _ (le_max_right t (1 + ε m))).symm.le.trans (hanti m (le_max_left t (1 + ε m)))
  have hdiv : ∀ s, 0 < s → s / ρ ≤ s / σ := fun s hs ↦ div_le_div_of_nonneg_left hs.le hσ hσρ
  have hD0 : ∀ m s, 0 < s → 0 ≤ φ m (s / ρ) - φ m (s / σ) := fun m s hs ↦
    sub_nonneg.2 (hanti m (hdiv s hs))
  have hD1 : ∀ m s, φ m (s / ρ) - φ m (s / σ) ≤ 1 := fun m s ↦ by
    linarith [hφ1 m (s / ρ), hφ0 m (s / σ)]
  have hDlo : ∀ m s, 0 < s → s ≤ σ → φ m (s / ρ) - φ m (s / σ) = 0 := by
    intro m s hs hsσ
    rw [hone m (s / ρ) ((div_le_one₀ hρ).2 (hsσ.trans hσρ)), hone m (s / σ) ((div_le_one₀ hσ).2 hsσ),
      sub_self]
  have hsq : ∀ m s, 0 < s → φ m (s / ρ) - φ m (s / σ) = 0 →
      ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n = 0 := by
    intro m s hs hD
    obtain ⟨h1, h2⟩ := hbd m s hs
    rw [hD, zero_div] at h1
    rw [hD, zero_div, mul_zero] at h2
    exact le_antisymm h2 h1
  have hklo : ∀ m s, 0 ≤ s → s ≤ σ →
      ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n = 0 := by
    intro m s hs hsσ
    rcases hs.eq_or_lt with rfl | hs
    · simp
    · exact hsq m s hs (hDlo m s hs hsσ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have hm : Measurable (fun p : ℝ × ℝ ↦ -(p.1 / p.2 ^ 2) * deriv (φ m) (p.1 / p.2) / p.2 ^ n) := by
      fun_prop
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc σ ρ))).measurable
  · intro m s hs
    rcases le_or_gt s σ with hsσ | hsσ
    · rw [hklo m s hs hsσ, abs_zero]
      positivity
    have hs0 : 0 < s := hσ.trans hsσ
    obtain ⟨h1, h2⟩ := hbd m s hs0
    have hDs : 0 ≤ (φ m (s / ρ) - φ m (s / σ)) / s ^ n :=
      div_nonneg (hD0 m s hs0) (pow_nonneg hs0.le n)
    rw [abs_of_nonneg (hDs.trans h1)]
    refine h2.trans ?_
    rw [div_eq_mul_one_div (2 ^ n) (σ ^ n)]
    refine mul_le_mul ?_ ?_ hDs (by positivity)
    · exact pow_le_pow_left₀ (by linarith [(hε01 m).1]) (by linarith [(hε01 m).2]) n
    · calc (φ m (s / ρ) - φ m (s / σ)) / s ^ n ≤ 1 / s ^ n :=
            div_le_div_of_nonneg_right (hD1 m s) (pow_nonneg hs0.le n)
        _ ≤ 1 / σ ^ n := one_div_le_one_div_of_le (pow_pos hσ n) (pow_le_pow_left₀ hσ.le hsσ.le n)
  · intro m s hs
    have hs0 : 0 < s := (mul_pos (by linarith [(hε01 m).1]) hρ).trans hs
    have h1 : 1 + ε m ≤ s / ρ := (le_div_iff₀ hρ).2 hs.le
    refine hsq m s hs0 ?_
    rw [hzero m _ h1, hzero m _ (h1.trans (hdiv s hs0)), sub_self]
  · intro s hs
    rcases le_or_gt s σ with hsσ | hsσ
    · rw [indicator_of_notMem (fun h : s ∈ Ioc σ ρ ↦ (not_lt.2 hsσ) h.1)]
      exact tendsto_const_nhds.congr fun m ↦ (hklo m s hs hsσ).symm
    have hs0 : 0 < s := hσ.trans hsσ
    rcases le_or_gt s ρ with hsρ | hsρ
    · rw [indicator_of_mem (show s ∈ Ioc σ ρ from ⟨hsσ, hsρ⟩)]
      have hev : ∀ᶠ m in atTop, ε m < s / σ - 1 :=
        hε.eventually_lt_const (by rw [sub_pos, one_lt_div₀ hσ]; exact hsσ)
      have hD : ∀ᶠ m in atTop, φ m (s / ρ) - φ m (s / σ) = 1 := by
        filter_upwards [hev] with m hm
        rw [hone m _ ((div_le_one₀ hρ).2 hsρ), hzero m _ (by linarith), sub_zero]
      have hup : Tendsto (fun m ↦ (1 + ε m) ^ n * (s ^ n)⁻¹) atTop (𝓝 ((s ^ n)⁻¹)) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hε).pow n |>.mul_const (s ^ n)⁻¹
        rwa [add_zero, one_pow, one_mul] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [hD] with m hm
        have h := (hbd m s hs0).1
        rwa [hm, one_div] at h
      · filter_upwards [hD] with m hm
        have h := (hbd m s hs0).2
        rwa [hm, one_div] at h
    · rw [indicator_of_notMem (fun h : s ∈ Ioc σ ρ ↦ (not_le.2 hsρ) h.2)]
      have hev : ∀ᶠ m in atTop, ε m < s / ρ - 1 :=
        hε.eventually_lt_const (by rw [sub_pos, one_lt_div₀ hρ]; exact hsρ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with m hm
      have h1 : 1 + ε m ≤ s / ρ := by linarith
      refine (hsq m s hs0 ?_).symm
      rw [hzero m _ h1, hzero m _ (h1.trans (hdiv s hs0)), sub_self]

private theorem tendsto_integral_radialKernel : ∀ (n : ℕ) (μ : Measure (E)) (u q : E → ℝ) (ξ : E) (σ ρ R A C : ℝ) (k : ℕ → ℝ → ℝ), IsFiniteMeasureOnCompacts μ → 0 < σ → ρ ≤ R → AEStronglyMeasurable u (μ.restrict (closedBall ξ R)) → AEStronglyMeasurable q (μ.restrict (closedBall ξ R)) → (∀ x ∈ closedBall ξ R, |u x| ≤ A ∧ |q x| ≤ 1) → (∀ m, Measurable (k m)) → (∀ m s, 0 ≤ s → |k m s| ≤ C) → (∀ m s, R < s → k m s = 0) → (∀ s, 0 ≤ s → Tendsto (fun m ↦ k m s) atTop (𝓝 ((Ioc σ ρ).indicator (fun s ↦ (s ^ n)⁻¹) s))) → IntegrableOn (fun x ↦ u x * (q x / ‖x - ξ‖ ^ n)) (closedBall ξ ρ \ closedBall ξ σ) μ ∧ Tendsto (fun m ↦ ∫ x, u x * q x * k m ‖x - ξ‖ ∂μ) atTop (𝓝 (∫ x in closedBall ξ ρ \ closedBall ξ σ, u x * (q x / ‖x - ξ‖ ^ n) ∂μ)) := by
  intro n μ u q ξ σ ρ R A C k hμ hσ hρR hu hq hbd hk hkC hk0 hlim
  have hBfin : μ (closedBall ξ R) < ⊤ := measure_closedBall_lt_top
  have hAB : closedBall ξ ρ \ closedBall ξ σ ⊆ closedBall ξ R :=
    fun x hx ↦ closedBall_subset_closedBall hρR hx.1
  have hAm : MeasurableSet (closedBall ξ ρ \ closedBall ξ σ) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hmemA : ∀ x, x ∈ closedBall ξ ρ \ closedBall ξ σ ↔ ‖x - ξ‖ ∈ Ioc σ ρ := by
    intro x
    simp only [Set.mem_sdiff, mem_closedBall, dist_eq_norm, mem_Ioc, not_le]
    tauto
  have hnotB : ∀ x, x ∉ closedBall ξ R → R < ‖x - ξ‖ := by
    intro x hx
    simpa [mem_closedBall, dist_eq_norm] using hx
  have hint : IntegrableOn (fun x ↦ u x * (q x / ‖x - ξ‖ ^ n))
      (closedBall ξ ρ \ closedBall ξ σ) μ := by
    have hmono : μ.restrict (closedBall ξ ρ \ closedBall ξ σ) ≤ μ.restrict (closedBall ξ R) :=
      Measure.restrict_mono hAB le_rfl
    have hrc : Continuous fun x : E ↦ ‖x - ξ‖ ^ n := by fun_prop
    refine IntegrableOn.of_bound ((measure_mono hAB).trans_lt hBfin)
      ((hu.mono_measure hmono).mul ((hq.mono_measure hmono).div₀ hrc.aestronglyMeasurable))
      (A / σ ^ n) ?_
    filter_upwards [ae_restrict_mem hAm] with x hx
    obtain ⟨hux, hqx⟩ := hbd x (hAB hx)
    have hA : 0 ≤ A := (abs_nonneg _).trans hux
    have hσn : 0 < σ ^ n := pow_pos hσ n
    have hrn : σ ^ n ≤ ‖x - ξ‖ ^ n := pow_le_pow_left₀ hσ.le ((hmemA x).1 hx).1.le n
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hσn.trans_le hrn)]
    calc |u x| * (|q x| / ‖x - ξ‖ ^ n) ≤ A * (1 / ‖x - ξ‖ ^ n) := by gcongr
      _ ≤ A * (1 / σ ^ n) := by gcongr
      _ = A / σ ^ n := by ring
  refine ⟨hint, ?_⟩
  rw [← integral_indicator hAm]
  refine tendsto_integral_filter_of_dominated_convergence
    ((closedBall ξ R).indicator fun _ ↦ A * C) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun m ↦ ?_
    have hF : (fun x ↦ u x * q x * k m ‖x - ξ‖) =
        (closedBall ξ R).indicator fun x ↦ u x * q x * k m ‖x - ξ‖ := by
      funext x
      by_cases hx : x ∈ closedBall ξ R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hk0 m _ (hnotB x hx), mul_zero]
    rw [hF, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
    have hkm : Measurable fun x : E ↦ k m ‖x - ξ‖ :=
      (hk m).comp (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
    exact (hu.mul hq).mul hkm.aestronglyMeasurable
  · refine Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ closedBall ξ R
    · rw [indicator_of_mem hx]
      obtain ⟨hux, hqx⟩ := hbd x hx
      have hA : 0 ≤ A := (abs_nonneg _).trans hux
      have hkx := hkC m ‖x - ξ‖ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |u x| * |q x| * |k m ‖x - ξ‖| ≤ A * 1 * C := by gcongr
        _ = A * C := by ring
    · rw [indicator_of_notMem hx, hk0 m _ (hnotB x hx), mul_zero, norm_zero]
  · exact (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hBfin.ne)
  · refine Eventually.of_forall fun x ↦ ?_
    convert (hlim ‖x - ξ‖ (norm_nonneg _)).const_mul (u x * q x) using 2
    by_cases hx : x ∈ closedBall ξ ρ \ closedBall ξ σ
    · rw [indicator_of_mem hx, indicator_of_mem ((hmemA x).1 hx)]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h ↦ hx ((hmemA x).2 h)]
      ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem tendsto_integral_curvatureTerm : ∀ (n : ℕ) (μ : Measure (E)) (G : E → ℝ) (ξ : E) (σ ρ R : ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ), 0 < σ → σ ≤ ρ → IntegrableOn G (closedBall ξ R) μ → Tendsto ε atTop (𝓝 0) → (∀ m, 0 < ε m) → (∀ m, (1 + ε m) * ρ ≤ R) → (∀ m, Continuous (φ m)) → (∀ m s, 0 ≤ φ m s ∧ φ m s ≤ 1) → (∀ m s, s ≤ 1 → φ m s = 1) → (∀ m s, 1 + ε m ≤ s → φ m s = 0) → IntegrableOn (fun τ ↦ (∫ x in closedBall ξ τ, G x ∂μ) / τ ^ (n + 1)) (Ioc σ ρ) ∧ Tendsto (fun m ↦ ∫ τ in Ioc σ ρ, (∫ x, φ m (‖x - ξ‖ / τ) * G x ∂μ) / τ ^ (n + 1)) atTop (𝓝 (∫ τ in Ioc σ ρ, (∫ x in closedBall ξ τ, G x ∂μ) / τ ^ (n + 1))) := by
  intro n μ G ξ σ ρ R φ ε hσ hσρ hG hε hεpos hεR hφc hφ01 hφ1 hφ0
  have hvan : ∀ m τ x, 0 < τ → τ ≤ ρ → x ∉ closedBall ξ R → φ m (‖x - ξ‖ / τ) = 0 := by
    intro m τ x hτ hτρ hx
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    refine hφ0 m _ ((le_div_iff₀ hτ).2 ?_)
    have := mul_le_mul_of_nonneg_left hτρ (by linarith [hεpos m] : (0 : ℝ) ≤ 1 + ε m)
    linarith [hεR m]
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, g = (closedBall ξ R).indicator fun x ↦ ‖G x‖ :=
    ⟨_, rfl⟩
  have hg_int : Integrable g μ := by
    rw [hg]
    exact IntegrableOn.integrable_indicator (Integrable.norm hG) measurableSet_closedBall
  have hg0 : ∀ x, 0 ≤ g x := by
    rw [hg]
    exact indicator_nonneg fun x _ ↦ norm_nonneg _
  have hdom : ∀ m τ x, 0 < τ → τ ≤ ρ → ‖φ m (‖x - ξ‖ / τ) * G x‖ ≤ g x := by
    intro m τ x hτ hτρ
    by_cases hx : x ∈ closedBall ξ R
    · rw [hg, indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (hφ01 m _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ01 m _).2
    · rw [hvan m τ x hτ hτρ hx, zero_mul, norm_zero]
      exact hg0 x
  have hmeas : ∀ m τ, 0 < τ → τ ≤ ρ →
      AEStronglyMeasurable (fun x ↦ φ m (‖x - ξ‖ / τ) * G x) μ := by
    intro m τ hτ hτρ
    have hc : Continuous fun x : E ↦ φ m (‖x - ξ‖ / τ) :=
      (hφc m).comp ((continuous_id.sub continuous_const).norm.div_const τ)
    have hind : (closedBall ξ R).indicator (fun x ↦ φ m (‖x - ξ‖ / τ) * G x) =
        fun x ↦ φ m (‖x - ξ‖ / τ) * G x := by
      funext x
      by_cases hx : x ∈ closedBall ξ R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hvan m τ x hτ hτρ hx, zero_mul]
    rw [← hind]
    exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2
      (hc.aestronglyMeasurable.mul hG.aestronglyMeasurable)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∫ x, g x ∂μ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact integral_nonneg hg0
  have hLbd : ∀ m τ, 0 < τ → τ ≤ ρ → ‖∫ x, φ m (‖x - ξ‖ / τ) * G x ∂μ‖ ≤ C := by
    intro m τ hτ hτρ
    rw [hC]
    exact norm_integral_le_of_norm_le hg_int (Eventually.of_forall fun x ↦ hdom m τ x hτ hτρ)
  have hLcont : ∀ m, ContinuousOn (fun τ ↦ ∫ x, φ m (‖x - ξ‖ / τ) * G x ∂μ) (Icc σ ρ) := by
    intro m
    refine continuousOn_of_dominated (fun τ hτ ↦ hmeas m τ (hσ.trans_le hτ.1) hτ.2)
      (fun τ hτ ↦ Eventually.of_forall fun x ↦ hdom m τ x (hσ.trans_le hτ.1) hτ.2) hg_int
      (Eventually.of_forall fun x ↦ ?_)
    refine ContinuousOn.mul ((hφc m).comp_continuousOn ?_) continuousOn_const
    exact continuousOn_const.div continuousOn_id fun τ hτ ↦ (hσ.trans_le hτ.1).ne'
  have hhmeas : ∀ m, AEStronglyMeasurable
      (fun τ ↦ (∫ x, φ m (‖x - ξ‖ / τ) * G x ∂μ) / τ ^ (n + 1)) (volume.restrict (Ioc σ ρ)) := by
    intro m
    have hcont : ContinuousOn (fun τ ↦ (∫ x, φ m (‖x - ξ‖ / τ) * G x ∂μ) / τ ^ (n + 1))
        (Icc σ ρ) :=
      (hLcont m).div (continuous_pow (n + 1)).continuousOn fun τ hτ ↦
        pow_ne_zero _ (hσ.trans_le hτ.1).ne'
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hlim : ∀ τ ∈ Ioc σ ρ, Tendsto (fun m ↦ (∫ x, φ m (‖x - ξ‖ / τ) * G x ∂μ) / τ ^ (n + 1))
      atTop (𝓝 ((∫ x in closedBall ξ τ, G x ∂μ) / τ ^ (n + 1))) := by
    intro τ hτ
    have hτR : ∀ m, (1 + ε m) * τ ≤ R := fun m ↦
      (mul_le_mul_of_nonneg_left hτ.2 (by linarith [hεpos m])).trans (hεR m)
    exact (tendsto_integral_radialCutoff μ G ξ τ R φ ε (hσ.trans hτ.1) hG
      hε hτR (fun m ↦ (hφc m).measurable) hφ01 hφ1 hφ0).div_const _
  have hhbd : ∀ m, ∀ τ ∈ Ioc σ ρ,
      ‖(∫ x, φ m (‖x - ξ‖ / τ) * G x ∂μ) / τ ^ (n + 1)‖ ≤ C / σ ^ (n + 1) := by
    intro m τ hτ
    have hτ0 : 0 < τ := hσ.trans hτ.1
    rw [norm_div, norm_pow, Real.norm_of_nonneg hτ0.le]
    exact (div_le_div_of_nonneg_right (hLbd m τ hτ0 hτ.2) (pow_nonneg hτ0.le _)).trans
      (div_le_div_of_nonneg_left hC0 (pow_pos hσ _) (pow_le_pow_left₀ hσ.le hτ.1.le _))
  have hlim_ae := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioc hlim
  have hint : IntegrableOn (fun τ ↦ (∫ x in closedBall ξ τ, G x ∂μ) / τ ^ (n + 1)) (Ioc σ ρ) :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (aestronglyMeasurable_of_tendsto_ae atTop hhmeas hlim_ae) (C / σ ^ (n + 1))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
        le_of_tendsto (hlim τ hτ).norm (Eventually.of_forall fun m ↦ hhbd m τ hτ))
  exact ⟨hint, tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C / σ ^ (n + 1))
    (Eventually.of_forall hhmeas)
    (Eventually.of_forall fun m ↦ ae_restrict_of_forall_mem measurableSet_Ioc (hhbd m))
    (integrableOn_const measure_Ioc_lt_top.ne) hlim_ae⟩

private theorem radialKernel_bounds : ∀ (n : ℕ) (φ : ℝ → ℝ) (ε σ ρ s : ℝ), ContDiff ℝ 1 φ → Antitone φ → (∀ t, t ≤ 1 → φ t = 1) → (∀ t, 1 + ε ≤ t → φ t = 0) → 0 < ε → 0 < σ → σ ≤ ρ → 0 < s → (φ (s / ρ) - φ (s / σ)) / s ^ n ≤ ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv φ (s / τ) / τ ^ n ∧ ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv φ (s / τ) / τ ^ n ≤ (1 + ε) ^ n * ((φ (s / ρ) - φ (s / σ)) / s ^ n) := by
  intro n φ ε σ ρ s hφ hanti hφ1 hφ0 hε hσ hσρ hs
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hφc : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφn : ∀ t, deriv φ t ≤ 0 := fun t ↦ hanti.deriv_nonpos
  have hlt : ∀ t, t < 1 → deriv φ t = 0 := by
    intro t ht
    have h : φ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu using hφ1 u hu.le
    rw [h.deriv_eq, deriv_const]
  have hgt : ∀ t, 1 + ε < t → deriv φ t = 0 := by
    intro t ht
    have h : φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using hφ0 u hu.le
    rw [h.deriv_eq, deriv_const]
  have hderiv : ∀ τ : ℝ, 0 < τ →
      HasDerivAt (fun τ ↦ φ (s / τ)) (-(s / τ ^ 2) * deriv φ (s / τ)) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun y : ℝ ↦ s / y) (-(s / τ ^ 2)) τ := by
      have h := (hasDerivAt_inv hτ.ne').const_mul s
      simp only [← div_eq_mul_inv] at h
      convert h using 1
      ring
    exact ((hφd (s / τ)).hasDerivAt.comp τ h1).congr_deriv (mul_comm _ _)
  have hne : ∀ τ ∈ Icc σ ρ, τ ≠ 0 := fun τ hτ ↦ (hσ.trans_le hτ.1).ne'
  have hg'c : ContinuousOn (fun τ : ℝ ↦ -(s / τ ^ 2) * deriv φ (s / τ)) (Icc σ ρ) :=
    ((continuousOn_const.div (continuousOn_id.pow 2) fun τ hτ ↦ pow_ne_zero 2 (hne τ hτ)).neg).mul
      (hφc.comp_continuousOn (continuousOn_const.div continuousOn_id hne))
  have hkc : ContinuousOn (fun τ : ℝ ↦ -(s / τ ^ 2) * deriv φ (s / τ) / τ ^ n) (Icc σ ρ) :=
    hg'c.div (continuousOn_id.pow n) fun τ hτ ↦ pow_ne_zero n (hne τ hτ)
  have hg'i : IntegrableOn (fun τ : ℝ ↦ -(s / τ ^ 2) * deriv φ (s / τ)) (Ioc σ ρ) :=
    hg'c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hki : IntegrableOn (fun τ : ℝ ↦ -(s / τ ^ 2) * deriv φ (s / τ) / τ ^ n) (Ioc σ ρ) :=
    hkc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hFTC : ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv φ (s / τ) = φ (s / ρ) - φ (s / σ) := by
    rw [← intervalIntegral.integral_of_le hσρ]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ φ (s / τ))
      (f' := fun τ ↦ -(s / τ ^ 2) * deriv φ (s / τ)) (fun τ hτ ↦ ?_) ?_
    · rw [uIcc_of_le hσρ] at hτ
      exact hderiv τ (hσ.trans_le hτ.1)
    · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hσρ])
  have hpt : ∀ τ ∈ Ioc σ ρ,
      -(s / τ ^ 2) * deriv φ (s / τ) / s ^ n ≤ -(s / τ ^ 2) * deriv φ (s / τ) / τ ^ n ∧
      -(s / τ ^ 2) * deriv φ (s / τ) / τ ^ n ≤
        (1 + ε) ^ n * (-(s / τ ^ 2) * deriv φ (s / τ) / s ^ n) := by
    intro τ hτ
    have hτ0 : 0 < τ := hσ.trans hτ.1
    have hg0 : 0 ≤ -(s / τ ^ 2) * deriv φ (s / τ) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (div_pos hs (pow_pos hτ0 2)).le) (hφn _)
    by_cases hd : deriv φ (s / τ) = 0
    · simp [hd]
    have ha : 1 ≤ s / τ := not_lt.1 fun h ↦ hd (hlt _ h)
    have hb : s / τ ≤ 1 + ε := not_lt.1 fun h ↦ hd (hgt _ h)
    rw [le_div_iff₀ hτ0, one_mul] at ha
    rw [div_le_iff₀ hτ0] at hb
    have hτn : 0 < τ ^ n := pow_pos hτ0 n
    have hsn : 0 < s ^ n := pow_pos hs n
    have hA : τ ^ n ≤ s ^ n := pow_le_pow_left₀ hτ0.le ha n
    have hB : s ^ n ≤ (1 + ε) ^ n * τ ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hs.le hb n
    refine ⟨div_le_div_of_nonneg_left hg0 hτn hA, ?_⟩
    rw [← mul_div_assoc, div_le_div_iff₀ hτn hsn]
    calc -(s / τ ^ 2) * deriv φ (s / τ) * s ^ n
        ≤ -(s / τ ^ 2) * deriv φ (s / τ) * ((1 + ε) ^ n * τ ^ n) :=
          mul_le_mul_of_nonneg_left hB hg0
      _ = (1 + ε) ^ n * (-(s / τ ^ 2) * deriv φ (s / τ)) * τ ^ n := by ring
  refine ⟨?_, ?_⟩
  · calc (φ (s / ρ) - φ (s / σ)) / s ^ n
        = ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv φ (s / τ) / s ^ n := by
          rw [integral_div, hFTC]
      _ ≤ ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv φ (s / τ) / τ ^ n :=
          setIntegral_mono_on (hg'i.div_const _) hki measurableSet_Ioc fun τ hτ ↦ (hpt τ hτ).1
  · calc ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv φ (s / τ) / τ ^ n
        ≤ ∫ τ in Ioc σ ρ, (1 + ε) ^ n * (-(s / τ ^ 2) * deriv φ (s / τ) / s ^ n) :=
          setIntegral_mono_on hki ((hg'i.div_const _).const_mul _) measurableSet_Ioc
            fun τ hτ ↦ (hpt τ hτ).2
      _ = (1 + ε) ^ n * ((φ (s / ρ) - φ (s / σ)) / s ^ n) := by
          rw [integral_const_mul, integral_div, hFTC]

private theorem smoothed_weighted_identity : ∀ (n : ℕ) (μ : Measure (E)) (u q G : E → ℝ) (φ : ℝ → ℝ) (ξ : E) (ε σ ρ R A : ℝ), IsFiniteMeasureOnCompacts μ → 0 < σ → σ ≤ ρ → 0 < ε → (1 + ε) * ρ < R → AEStronglyMeasurable u (μ.restrict (closedBall ξ R)) → AEStronglyMeasurable q (μ.restrict (closedBall ξ R)) → (∀ x ∈ closedBall ξ R, |u x| ≤ A ∧ |q x| ≤ 1) → IntegrableOn G (closedBall ξ R) μ → ContDiff ℝ 1 φ → (∀ t, 1 + ε ≤ t → φ t = 0) → (∀ τ ∈ Icc σ ρ, (n : ℝ) * ∫ x, u x * φ (‖x - ξ‖ / τ) ∂μ + ∫ x, u x * (1 - q x) * (‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ)) ∂μ + ∫ x, φ (‖x - ξ‖ / τ) * G x ∂μ = 0) → (∫ x, u x * φ (‖x - ξ‖ / ρ) ∂μ) / ρ ^ n - (∫ x, u x * φ (‖x - ξ‖ / σ) ∂μ) / σ ^ n = ∫ x, u x * q x * (∫ τ in Ioc σ ρ, -(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ) / τ ^ n) ∂μ + ∫ τ in Ioc σ ρ, (∫ x, φ (‖x - ξ‖ / τ) * G x ∂μ) / τ ^ (n + 1) := by
  intro n μ u q G φ ξ ε σ ρ R A hμ hσ hσρ hε hR hu hq huq hG hφ hφ0 hODE
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have hτ : ∀ τ ∈ Icc σ ρ, 0 < τ ∧ (1 + ε) * τ < R := fun τ hτσ ↦
    ⟨hσ.trans_le hτσ.1, (mul_le_mul_of_nonneg_left hτσ.2 hc.le).trans_lt hR⟩
  have huA : ∀ x ∈ closedBall ξ R, |u x| ≤ A := fun x hx ↦ (huq x hx).1
  have huqm : AEStronglyMeasurable (fun x ↦ u x * q x) (μ.restrict (closedBall ξ R)) :=
    hu.fun_mul hq
  have huqA : ∀ x ∈ closedBall ξ R, |u x * q x| ≤ A := fun x hx ↦ by
    rw [abs_mul, ← mul_one A]
    exact mul_le_mul (huq x hx).1 (huq x hx).2 (abs_nonneg _) ((abs_nonneg _).trans (huq x hx).1)
  have huqi : IntegrableOn (fun x ↦ u x * q x) (closedBall ξ R) μ :=
    IntegrableOn.of_bound (isCompact_closedBall ξ R).measure_lt_top huqm A
      (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦
        (Real.norm_eq_abs _).trans_le (huqA x hx))
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ' : ∀ s, 1 + ε < s → deriv φ s = 0 := by
    intro s hs
    have h : φ =ᶠ[𝓝 s] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦ hφ0 t (le_of_lt ht)
    rw [h.deriv_eq, deriv_const]
  have hD := fun τ (hτσ : τ ∈ Icc σ ρ) ↦ hasDerivAt_integral_radialCutoff μ u φ ξ
    (1 + ε) R A τ hμ hφ hφ0 hc (hτ τ hτσ).1 (hτ τ hτσ).2 hu huA
  have hDq := fun τ (hτσ : τ ∈ Icc σ ρ) ↦ hasDerivAt_integral_radialCutoff μ
    (fun x ↦ u x * q x) φ ξ (1 + ε) R A τ hμ hφ hφ0 hc (hτ τ hτσ).1 (hτ τ hτσ).2 huqm huqA
  have hE : ∀ τ ∈ Icc σ ρ, (n : ℝ) * (∫ x, u x * φ (‖x - ξ‖ / τ) ∂μ) -
      τ * (∫ x, u x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ)) ∂μ) +
      τ * (∫ x, u x * q x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ)) ∂μ) +
      ∫ x, φ (‖x - ξ‖ / τ) * G x ∂μ = 0 := by
    intro τ hτσ
    have hτ0 : τ ≠ 0 := (hτ τ hτσ).1.ne'
    have hmid : ∫ x, u x * (1 - q x) * (‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ)) ∂μ =
        ∫ x, (-τ * (u x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ))) +
          τ * (u x * q x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ)))) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      field_simp
      ring
    rw [integral_add ((hD τ hτσ).2.1.const_mul (-τ)) ((hDq τ hτσ).2.1.const_mul τ),
      integral_const_mul, integral_const_mul] at hmid
    linear_combination hODE τ hτσ - hmid
  have hL : ContinuousOn (fun τ ↦ ∫ x, φ (‖x - ξ‖ / τ) * G x ∂μ) (Icc σ ρ) :=
    (continuousOn_integral_radialCutoff μ G φ ξ (1 + ε) σ ρ R hσ hc hR hG
      hφ.continuous fun t ht ↦ hφ0 t ht.le).congr fun τ _ ↦
      integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hJ : ContinuousOn
      (fun τ ↦ ∫ x, u x * q x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ)) ∂μ) (Icc σ ρ) := by
    have hK := continuousOn_integral_radialCutoff μ (fun x ↦ u x * q x)
      (fun s ↦ s * deriv φ s) ξ (1 + ε) σ ρ R hσ hc hR huqi (continuous_id.mul hφ'c)
      fun s hs ↦ by simp only [hφ' s hs, mul_zero]
    refine (hK.fun_neg.div₀ continuousOn_id fun τ hτσ ↦ (hτ τ hτσ).1.ne').congr fun τ _ ↦ ?_
    change ∫ x, u x * q x * (-(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ)) ∂μ =
      -(∫ x, u x * q x * (‖x - ξ‖ / τ * deriv φ (‖x - ξ‖ / τ)) ∂μ) / τ
    rw [← integral_neg, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hftc := scaled_integral_eq_of_hasDerivAt n (fun t ↦ ∫ x, u x * φ (‖x - ξ‖ / t) ∂μ)
    (fun t ↦ ∫ x, u x * (-(‖x - ξ‖ / t ^ 2) * deriv φ (‖x - ξ‖ / t)) ∂μ)
    (fun t ↦ ∫ x, u x * q x * (-(‖x - ξ‖ / t ^ 2) * deriv φ (‖x - ξ‖ / t)) ∂μ)
    (fun t ↦ ∫ x, φ (‖x - ξ‖ / t) * G x ∂μ) σ ρ hσ hσρ (fun τ hτσ ↦ (hD τ hτσ).2.2) hE hJ hL
  rw [integral_radialKernel_swap n μ (fun x ↦ u x * q x) (deriv φ) ξ (1 + ε) σ ρ R A
    hμ hσ hc hR huqm huqA hφ'c hφ'] at hftc
  exact hftc

private theorem weighted_identity_of_smoothed : ∀ (n : ℕ) (μ : Measure (E)) (u q G : E → ℝ) (ξ : E) (σ ρ R A : ℝ), IsFiniteMeasureOnCompacts μ → 0 < σ → σ ≤ ρ → ρ < R → AEStronglyMeasurable u (μ.restrict (closedBall ξ R)) → AEStronglyMeasurable q (μ.restrict (closedBall ξ R)) → (∀ x ∈ closedBall ξ R, |u x| ≤ A ∧ |q x| ≤ 1) → IntegrableOn G (closedBall ξ R) μ → (∀ (ε : ℝ) (φ : ℝ → ℝ), 0 < ε → (1 + ε) * ρ < R → ContDiff ℝ 1 φ → Antitone φ → (∀ t, t ≤ 1 → φ t = 1) → (∀ t, 1 + ε ≤ t → φ t = 0) → (∫ x, u x * φ (‖x - ξ‖ / ρ) ∂μ) / ρ ^ n - (∫ x, u x * φ (‖x - ξ‖ / σ) ∂μ) / σ ^ n = ∫ x, u x * q x * (∫ τ in Ioc σ ρ, -(‖x - ξ‖ / τ ^ 2) * deriv φ (‖x - ξ‖ / τ) / τ ^ n) ∂μ + ∫ τ in Ioc σ ρ, (∫ x, φ (‖x - ξ‖ / τ) * G x ∂μ) / τ ^ (n + 1)) → IntegrableOn (fun τ ↦ (∫ x in closedBall ξ τ, G x ∂μ) / τ ^ (n + 1)) (Ioc σ ρ) ∧ IntegrableOn (fun x ↦ u x * (q x / ‖x - ξ‖ ^ n)) (closedBall ξ ρ \ closedBall ξ σ) μ ∧ (∫ x in closedBall ξ ρ, u x ∂μ) / ρ ^ n - (∫ x in closedBall ξ σ, u x ∂μ) / σ ^ n = ∫ x in closedBall ξ ρ \ closedBall ξ σ, u x * (q x / ‖x - ξ‖ ^ n) ∂μ + ∫ τ in Ioc σ ρ, (∫ x in closedBall ξ τ, G x ∂μ) / τ ^ (n + 1) := by
  intro n μ u q G ξ σ ρ R A hμ hσ hσρ hρR hu hq hbd hG hS
  have hρ : 0 < ρ := hσ.trans_le hσρ
  obtain ⟨φ, ε, hε, hφ⟩ :=
    exists_cutoff_seq _ (lt_min one_pos (div_pos (sub_pos.2 hρR) hρ))
  have hε0 : ∀ m, 0 < ε m := fun m ↦ (hφ m).1
  have hε1 : ∀ m, ε m ≤ 1 := fun m ↦ ((hφ m).2.1.trans_le (min_le_left _ _)).le
  have hC1 : ∀ m, ContDiff ℝ 1 (φ m) := fun m ↦ (hφ m).2.2.1
  have hanti : ∀ m, Antitone (φ m) := fun m ↦ (hφ m).2.2.2.1
  have hone : ∀ m t, t ≤ 1 → φ m t = 1 := fun m ↦ (hφ m).2.2.2.2.1
  have hzero : ∀ m t, 1 + ε m ≤ t → φ m t = 0 := fun m ↦ (hφ m).2.2.2.2.2.1
  have h01 : ∀ m t, 0 ≤ φ m t ∧ φ m t ≤ 1 := fun m ↦ (hφ m).2.2.2.2.2.2
  have hεR : ∀ m, (1 + ε m) * ρ < R := by
    intro m
    have h := (hφ m).2.1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hρ] at h
    linarith
  have hSm := fun m ↦ hS (ε m) (φ m) (hε0 m) (hεR m) (hC1 m) (hanti m) (hone m) (hzero m)
  obtain ⟨hkm, hkC, hk0, hklim⟩ := radialKernel_limit n σ ρ φ ε hσ hσρ hε
    (fun m ↦ ⟨hε0 m, hε1 m⟩) hanti hone hzero fun m s hs ↦
      radialKernel_bounds n (φ m) (ε m) σ ρ s (hC1 m) (hanti m) (hone m)
        (hzero m) (hε0 m) hσ hσρ hs
  obtain ⟨hii, hK⟩ := tendsto_integral_radialKernel n μ u q ξ σ ρ R A
    (2 ^ n / σ ^ n) (fun m s ↦ ∫ τ in Ioc σ ρ, -(s / τ ^ 2) * deriv (φ m) (s / τ) / τ ^ n) hμ hσ
    hρR.le hu hq hbd hkm hkC (fun m s hs ↦ hk0 m s ((hεR m).trans hs)) hklim
  obtain ⟨hi, hT⟩ := tendsto_integral_curvatureTerm n μ G ξ σ ρ R φ ε hσ hσρ hG
    hε hε0 (fun m ↦ (hεR m).le) (fun m ↦ (hC1 m).continuous) h01 hone hzero
  have huR : IntegrableOn u (closedBall ξ R) μ := by
    refine IntegrableOn.of_bound measure_closedBall_lt_top hu A ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact (hbd x hx).1
  have hmeas : ∀ m, Measurable (φ m) := fun m ↦ (hC1 m).continuous.measurable
  have hUρ := tendsto_integral_radialCutoff μ u ξ ρ R φ ε hρ huR hε
    (fun m ↦ (hεR m).le) hmeas h01 hone hzero
  have hUσ := tendsto_integral_radialCutoff μ u ξ σ R φ ε hσ huR hε
    (fun m ↦ (mul_le_mul_of_nonneg_left hσρ (by linarith [hε0 m])).trans (hεR m).le) hmeas h01
    hone hzero
  have hcomm : ∀ m (t : ℝ), ∫ x, φ m (‖x - ξ‖ / t) * u x ∂μ = ∫ x, u x * φ m (‖x - ξ‖ / t) ∂μ :=
    fun m t ↦ integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  refine ⟨hi, hii, tendsto_nhds_unique (((hUρ.div_const (ρ ^ n)).sub
    (hUσ.div_const (σ ^ n))).congr fun m ↦ ?_) ((hK.add hT).congr fun m ↦ (hSm m).symm)⟩
  rw [hcomm, hcomm]

namespace Varifold

private theorem exists_measurableEmbedding_graph {V : RectifiableVarifold (E := E) n} {M : Set E}
    {P : E → Grassmannian n E} (hP : V.HasAETangentPlane M P) :
    ∃ Q : E → Grassmannian n E, P =ᵐ[V.weight] Q ∧
      MeasurableEmbedding (fun x : E ↦ (x, Q x)) ∧
      V.toMeasure = V.weight.map (fun x ↦ (x, Q x)) := by
  obtain ⟨hPm, hV, -⟩ := hP
  have hQ : Measurable (hPm.mk P) := hPm.measurable_mk
  refine ⟨hPm.mk P, hPm.ae_eq_mk, ?_, ?_⟩
  · refine MeasurableEmbedding.of_measurable_inverse (measurable_id.prodMk hQ) ?_
      measurable_fst fun x ↦ rfl
    have hrange : range (fun x : E ↦ (x, hPm.mk P x)) =
        {z : E × Grassmannian n E | hPm.mk P z.1 = z.2} := by
      ext ⟨x, S⟩
      simp only [mem_range, Prod.mk.injEq, Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, hy1, hy2⟩ ↦ hy1 ▸ hy2, fun h ↦ ⟨x, rfl, h⟩⟩
    rw [hrange]
    exact measurableSet_eq_fun (hQ.comp measurable_fst) measurable_snd
  · rw [hV]
    exact Measure.map_congr (hPm.ae_eq_mk.mono fun x hx ↦ by simp only [hx])

theorem RectifiableVarifold.HasAETangentPlane.setIntegral_toMeasure
    {V : RectifiableVarifold (E := E) n} {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E × Grassmannian n E → F) {A : Set E} (hA : MeasurableSet A) :
    ∫ z in A ×ˢ (univ : Set (Grassmannian n E)), g z ∂V.toMeasure =
      ∫ x in A, g (x, P x) ∂V.weight := by
  obtain ⟨Q, hPQ, hφ, hmap⟩ := exists_measurableEmbedding_graph hP
  have hpre : (fun x : E ↦ (x, Q x)) ⁻¹' (A ×ˢ (univ : Set (Grassmannian n E))) = A := by
    ext x
    simp
  rw [hmap, hφ.setIntegral_map, hpre]
  exact setIntegral_congr_ae hA (hPQ.mono fun x hx _ ↦ by simp only [hx])

theorem RectifiableVarifold.HasAETangentPlane.integral_toMeasure
    {V : RectifiableVarifold (E := E) n} {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E × Grassmannian n E → F) :
    ∫ z, g z ∂V.toMeasure = ∫ x, g (x, P x) ∂V.weight := by
  have h := hP.setIntegral_toMeasure g MeasurableSet.univ
  rwa [univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ] at h

theorem RectifiableVarifold.HasAETangentPlane.integrableOn_toMeasure_iff
    {V : RectifiableVarifold (E := E) n} {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {F : Type*} [NormedAddCommGroup F]
    (g : E × Grassmannian n E → F) (A : Set E) :
    IntegrableOn g (A ×ˢ (univ : Set (Grassmannian n E))) V.toMeasure ↔
      IntegrableOn (fun x ↦ g (x, P x)) A V.weight := by
  obtain ⟨Q, hPQ, hφ, hmap⟩ := exists_measurableEmbedding_graph hP
  have hpre : (fun x : E ↦ (x, Q x)) ⁻¹' (A ×ˢ (univ : Set (Grassmannian n E))) = A := by
    ext x
    simp
  rw [hmap, hφ.integrableOn_map_iff, hpre]
  exact integrableOn_congr_fun_ae (ae_restrict_of_ae (hPQ.mono fun x hx ↦ by
    simp only [Function.comp_apply, hx]))

theorem RectifiableVarifold.weighted_monotonicity_identity
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {U : Set E} {H : E → E} {h : E → ℝ} {ξ : E} {σ ρ : ℝ}
    (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H)
    (hh : ContDiffOn ℝ 1 h U) (hsupp : tsupport h ∩ closedBall ξ ρ ⊆ U)
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    IntegrableOn (fun τ ↦ (∫ x in closedBall ξ τ, inner ℝ (x - ξ)
        ((P x).starProjection (gradient h x) + h x • H x) ∂V.weight) / τ ^ (n + 1))
      (Ioc σ ρ) ∧
    IntegrableOn (fun x ↦ h x *
        (‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n))
      (closedBall ξ ρ \ closedBall ξ σ) V.weight ∧
    (∫ x in closedBall ξ ρ, h x ∂V.weight) / ρ ^ n -
        (∫ x in closedBall ξ σ, h x ∂V.weight) / σ ^ n =
      ∫ x in closedBall ξ ρ \ closedBall ξ σ, h x *
          (‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n) ∂V.weight +
        ∫ τ in Ioc σ ρ, (∫ x in closedBall ξ τ, inner ℝ (x - ξ)
          ((P x).starProjection (gradient h x) + h x • H x) ∂V.weight) / τ ^ (n + 1) := by
  have hfin : IsFiniteMeasureOnCompacts V.weight := inferInstance
  have hmeas : AEStronglyMeasurable (fun x ↦ (P x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable
      hP.1.aestronglyMeasurable
  obtain ⟨R, A, hρR, hu, hq, hbd, hG, hode⟩ :=
    exists_radius_cutoff_identity V.weight P U H h ξ ρ hfin hmeas hU hH.1 hh hsupp
      (hσ.trans_le hσρ) fun γ hγ hX ↦ integral_weighted_radial_firstVariation V hP hU hH hh hγ hX
  exact weighted_identity_of_smoothed n V.weight h
    (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)
    (fun x ↦ inner ℝ (x - ξ) ((P x).starProjection (gradient h x) + h x • H x)) ξ σ ρ R A hfin
    hσ hσρ hρR hu hq hbd hG fun ε φ hε hεR hφ _ h1 h0 ↦
      smoothed_weighted_identity n V.weight h
        (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2)
        (fun x ↦ inner ℝ (x - ξ) ((P x).starProjection (gradient h x) + h x • H x)) φ ξ ε σ ρ
        R A hfin hσ hσρ hε hεR hu hq hbd hG hφ h0 fun τ hτ ↦
          hode ε φ hε hεR hφ h1 h0 τ (hσ.trans_le hτ.1) hτ.2

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
