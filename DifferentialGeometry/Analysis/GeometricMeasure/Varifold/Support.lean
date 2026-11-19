/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.RadialField
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import DifferentialGeometry.Analysis.Convex.Compact
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {N n : ℕ}

namespace Varifold

private theorem exists_radial_cutoff_test_field (K : Set (EuclideanSpace ℝ (Fin N))) (ξ : EuclideanSpace ℝ (Fin N)) (R ε : ℝ)
    (hK : IsCompact K) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) (γ : ℝ → ℝ), ContDiff ℝ 1 ζ ∧ (∀ x ∈ K, ζ x = 1 ∧ gradient ζ x = 0) ∧
      ContDiff ℝ 1 γ ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ γ t ∧ 0 ≤ deriv γ t) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ R + ε → γ t = 0) ∧ (∀ t : ℝ, R + ε < t → 0 < γ t) ∧
      ContDiff ℝ 1 (fun x ↦ (ζ x * γ ‖x - ξ‖) • (x - ξ)) ∧
      HasCompactSupport (fun x ↦ (ζ x * γ ‖x - ξ‖) • (x - ξ)) ∧
      tsupport (fun x ↦ (ζ x * γ ‖x - ξ‖) • (x - ξ)) ⊆ (closedBall ξ R)ᶜ := by
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball ξ
  have hρ₀ : 0 < |ρ| + 1 := by positivity
  have hKW : K ⊆ ball ξ (|ρ| + 1) := hρ.trans (ball_subset_ball (by linarith [le_abs_self ρ]))
  let f : ContDiffBump ξ := ⟨|ρ| + 1, |ρ| + 2, hρ₀, by linarith⟩
  have hc : 0 < R + ε := by linarith
  have hzero : ∀ t : ℝ, 0 ≤ t → t ≤ R + ε → expNegInvGlue (t ^ 2 - (R + ε) ^ 2) = 0 :=
    fun t ht htc ↦ expNegInvGlue.zero_of_nonpos (by nlinarith)
  refine ⟨f, fun t ↦ expNegInvGlue (t ^ 2 - (R + ε) ^ 2), f.contDiff, fun x hx ↦ ?_,
    expNegInvGlue.contDiff.comp (((contDiff_id : ContDiff ℝ 1 fun t : ℝ => t).pow 2).sub
      (contDiff_const : ContDiff ℝ 1 fun _ : ℝ => (R + ε) ^ 2)), fun t ht ↦ ?_, hzero,
    fun t ht ↦ expNegInvGlue.pos_of_pos (by nlinarith), ?_, ?_, ?_⟩
  · have h1 : (f : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[𝓝 x] fun _ ↦ 1 := f.eventuallyEq_one_of_mem_ball (hKW hx)
    exact ⟨h1.eq_of_nhds, h1.gradient_eq.trans (gradient_fun_const x 1)⟩
  · refine ⟨expNegInvGlue.nonneg _, ?_⟩
    have hin : HasDerivAt (fun t : ℝ ↦ t ^ 2 - (R + ε) ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const ((R + ε) ^ 2)
    have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (t ^ 2 - (R + ε) ^ 2))
        (t ^ 2 - (R + ε) ^ 2) :=
      ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hd := hg.comp t hin
    rw [Function.comp_def] at hd
    rw [hd.deriv]
    exact mul_nonneg expNegInvGlue.monotone.deriv_nonneg (by linarith)
  · have hγ : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin N) ↦ expNegInvGlue (‖x - ξ‖ ^ 2 - (R + ε) ^ 2) :=
      expNegInvGlue.contDiff.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)
    exact (f.contDiff.mul hγ).smul (contDiff_id.sub contDiff_const)
  · exact f.hasCompactSupport.mono fun x hx hfx ↦ hx (by simp [hfx])
  · have hcl : IsClosed {x : EuclideanSpace ℝ (Fin N) | R + ε ≤ ‖x - ξ‖} :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans fun x hx ↦ ?_
    · by_contra hlt
      exact hx (by simp [hzero ‖x - ξ‖ (norm_nonneg _) (not_le.1 hlt).le])
    · simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      exact lt_of_lt_of_le (by linarith) hx

private theorem aestronglyMeasurable_normalProjection_sq_div (c : EuclideanSpace ℝ (Fin N))
    (μ : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) :
    AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
      (EuclideanSpace ℝ (Fin N)) ↦ ‖z.2.normalProjection (z.1 - c)‖ ^ 2 / ‖z.1 - c‖ ^ 2) μ := by
  have hnp : Continuous fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
      (EuclideanSpace ℝ (Fin N)) ↦ z.2.normalProjection (z.1 - c) := by
    have hEq : (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
        z.2.normalProjection (z.1 - c)) =
        fun z ↦ (z.1 - c) - z.2.starProjection (z.1 - c) := by
      funext z
      simp only [Grassmannian.normalProjection, Grassmannian.starProjection,
        Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply]
    rw [hEq]
    exact (continuous_fst.sub continuous_const).sub
      (((Grassmannian.continuous_starProjection (n := n)
        (E := EuclideanSpace ℝ (Fin N))).comp continuous_snd).clm_apply
        (continuous_fst.sub continuous_const))
  exact (hnp.norm.pow 2).measurable.div
    ((continuous_fst.sub continuous_const).norm.pow 2).measurable |>.aestronglyMeasurable

private theorem support_subset_closedBall_of_radial_identity (μ : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ) (γ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin N)) (R ε : ℝ)
    (hn : 0 < n) (hε : 0 < ε) (hfin : IsFiniteMeasureOnCompacts μ)
    (hcpt : IsCompact μ.support)
    (hHloc : LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ H z.1)
      (Prod.fst ⁻¹' (closedBall ξ R)ᶜ) μ)
    (hq : AEStronglyMeasurable q μ) (hq01 : ∀ z, 0 ≤ q z ∧ q z ≤ 1)
    (hγ : ContDiff ℝ 1 γ) (hγnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ γ t ∧ 0 ≤ deriv γ t)
    (hγ0 : ∀ t : ℝ, 0 ≤ t → t ≤ R + ε → γ t = 0)
    (hγpos : ∀ t : ℝ, R + ε < t → 0 < γ t)
    (hC : ∀ᵐ z ∂μ, R < ‖z.1 - ξ‖ → (n : ℝ)⁻¹ * |inner ℝ (z.1 - ξ) (H z.1)| < 1)
    (hId : ∫ z in Prod.fst ⁻¹' (closedBall ξ R)ᶜ,
        ((n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ * (1 - q z)) ∂μ =
      -∫ z in Prod.fst ⁻¹' (closedBall ξ R)ᶜ,
        γ ‖z.1 - ξ‖ * inner ℝ (z.1 - ξ) (H z.1) ∂μ) :
    μ.support ⊆ {z | ‖z.1 - ξ‖ ≤ R + ε} := by
  have hUm : MeasurableSet (Prod.fst ⁻¹' (closedBall ξ R)ᶜ) :=
    measurableSet_closedBall.compl.preimage (measurable_fst (β := Grassmannian n (EuclideanSpace ℝ (Fin N))))
  have hγc : Continuous γ := hγ.continuous
  have hγ'c : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hrc : Continuous fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ ‖z.1 - ξ‖ :=
    (continuous_fst.sub continuous_const).norm
  have hr0 : ∀ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), 0 ≤ ‖z.1 - ξ‖ := fun z ↦ norm_nonneg _
  have hae : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae
  have : IsFiniteMeasure μ := ⟨(measure_univ_le_add_compl μ.support).trans_lt
    (by rw [Measure.measure_compl_support, add_zero]; exact hcpt.measure_lt_top)⟩
  set F : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ := fun z ↦
    (n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ * (1 - q z) with hFdef
  set G : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ :=
    fun z ↦ γ ‖z.1 - ξ‖ * inner ℝ (z.1 - ξ) (H z.1) with hGdef
  have hFlow : ∀ z, (n : ℝ) * γ ‖z.1 - ξ‖ ≤ F z := fun z ↦ by
    have := mul_nonneg (mul_nonneg (hr0 z) (hγnn _ (hr0 z)).2) (sub_nonneg.2 (hq01 z).2)
    simp only [hFdef]
    linarith
  have hFle : ∀ z, F z ≤ (n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ := fun z ↦ by
    have := mul_le_of_le_one_right (mul_nonneg (hr0 z) (hγnn _ (hr0 z)).2)
      (sub_le_self 1 (hq01 z).1)
    simp only [hFdef]
    linarith
  have hFnn : ∀ z, 0 ≤ F z := fun z ↦
    (mul_nonneg (Nat.cast_nonneg n) (hγnn _ (hr0 z)).1).trans (hFlow z)
  obtain ⟨C₁, hC₁⟩ := hcpt.exists_bound_of_continuousOn
    (f := fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ (n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖)
    ((continuous_const.mul (hγc.comp hrc)).add (hrc.mul (hγ'c.comp hrc))).continuousOn
  have hFmeas : AEStronglyMeasurable F μ :=
    (continuous_const.mul (hγc.comp hrc)).aestronglyMeasurable.add
      ((hrc.mul (hγ'c.comp hrc)).aestronglyMeasurable.mul (aestronglyMeasurable_const.sub hq))
  have hFint : Integrable F μ := by
    refine Integrable.of_bound hFmeas C₁ ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnn z)]
    exact (hFle z).trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₁ z hz))
  set S : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) := μ.support ∩ {z | R + ε ≤ ‖z.1 - ξ‖}
  have hSc : IsCompact S := hcpt.inter_right (isClosed_le continuous_const hrc)
  have hSU : S ⊆ Prod.fst ⁻¹' (closedBall ξ R)ᶜ := fun z hz ↦ by
    have : R + ε ≤ ‖z.1 - ξ‖ := hz.2
    simp only [mem_preimage, mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
    linarith
  have hHS : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ H z.1) S μ :=
    hHloc.integrableOn_compact_subset hSU hSc
  obtain ⟨C₂, hC₂⟩ := hcpt.exists_bound_of_continuousOn
    (f := fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ γ ‖z.1 - ξ‖ * ‖z.1 - ξ‖)
    ((hγc.comp hrc).mul hrc).continuousOn
  have hGmeas : AEStronglyMeasurable G (μ.restrict S) :=
    (hγc.comp hrc).aestronglyMeasurable.mul (continuous_inner.comp_aestronglyMeasurable
      ((continuous_fst.sub continuous_const).aestronglyMeasurable.prodMk
        hHS.aestronglyMeasurable))
  have hGS : IntegrableOn G S μ := by
    refine Integrable.mono' (hHS.norm.const_mul C₂) hGmeas ?_
    filter_upwards [ae_restrict_mem hSc.isClosed.measurableSet] with z hz
    have hg := (hγnn ‖z.1 - ξ‖ (hr0 z)).1
    have hb := hC₂ z hz.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (hr0 z))] at hb
    calc ‖G z‖ = γ ‖z.1 - ξ‖ * |inner ℝ (z.1 - ξ) (H z.1)| := by
          simp only [hGdef, norm_mul, Real.norm_eq_abs, abs_of_nonneg hg]
      _ ≤ γ ‖z.1 - ξ‖ * (‖z.1 - ξ‖ * ‖H z.1‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hg
      _ = γ ‖z.1 - ξ‖ * ‖z.1 - ξ‖ * ‖H z.1‖ := by ring
      _ ≤ C₂ * ‖H z.1‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hGU : IntegrableOn G (Prod.fst ⁻¹' (closedBall ξ R)ᶜ) μ := by
    refine hGS.of_ae_sdiff_eq_zero hUm.nullMeasurableSet ?_
    filter_upwards [hae] with z hz hzUS
    have hlt : ‖z.1 - ξ‖ < R + ε := lt_of_not_ge fun h ↦ hzUS.2 ⟨hz, h⟩
    simp only [hGdef, hγ0 _ (hr0 z) hlt.le, zero_mul]
  have hsum : ∫ z in Prod.fst ⁻¹' (closedBall ξ R)ᶜ, (F z + G z) ∂μ = 0 := by
    rw [integral_add hFint.integrableOn hGU]
    have h : ∫ z in Prod.fst ⁻¹' (closedBall ξ R)ᶜ, F z ∂μ =
        -∫ z in Prod.fst ⁻¹' (closedBall ξ R)ᶜ, G z ∂μ := hId
    linarith
  have hkey : ∀ z, γ ‖z.1 - ξ‖ * ((n : ℝ) - |inner ℝ (z.1 - ξ) (H z.1)|) ≤ F z + G z :=
    fun z ↦ by
    have h1 : γ ‖z.1 - ξ‖ * -|inner ℝ (z.1 - ξ) (H z.1)| ≤ G z :=
      mul_le_mul_of_nonneg_left (neg_abs_le _) (hγnn ‖z.1 - ξ‖ (hr0 z)).1
    have h2 := hFlow z
    linarith
  have hCU : ∀ᵐ z ∂μ, R < ‖z.1 - ξ‖ → |inner ℝ (z.1 - ξ) (H z.1)| < (n : ℝ) := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    filter_upwards [hC] with z hz hzR
    have h1 := mul_lt_mul_of_pos_left (hz hzR) hpos
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at h1
    exact h1
  have hnn : 0 ≤ᵐ[μ.restrict (Prod.fst ⁻¹' (closedBall ξ R)ᶜ)] fun z ↦ F z + G z := by
    rw [EventuallyLE, ae_restrict_iff' hUm]
    filter_upwards [hCU] with z hx hzU
    have hz' : R < ‖z.1 - ξ‖ := by
      simpa only [mem_preimage, mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using hzU
    exact (mul_nonneg (hγnn _ (hr0 z)).1 (sub_nonneg.2 (hx hz').le)).trans (hkey z)
  have hzero : (fun z ↦ F z + G z) =ᵐ[μ.restrict (Prod.fst ⁻¹' (closedBall ξ R)ᶜ)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (hFint.integrableOn.add hGU)).1 hsum
  have hγU : ∀ᵐ z ∂μ, R < ‖z.1 - ξ‖ → γ ‖z.1 - ξ‖ = 0 := by
    rw [EventuallyEq, ae_restrict_iff' hUm] at hzero
    filter_upwards [hzero, hCU] with z hz hCz hzU
    have hk := hkey z
    have h0 : F z + G z = 0 := hz (by
      simpa only [mem_preimage, mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using hzU)
    by_contra hne
    have hpos := mul_pos (lt_of_le_of_ne (hγnn _ (hr0 z)).1 (Ne.symm hne)) (sub_pos.2 (hCz hzU))
    linarith
  have hO : IsOpen {z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) | R + ε < ‖z.1 - ξ‖} :=
    isOpen_lt continuous_const hrc
  have hμO : μ {z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) | R + ε < ‖z.1 - ξ‖} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hγU] with z hz hzO
    exact (hγpos _ hzO).ne' (hz (by linarith))
  intro z hz
  have hzO : z ∉ {z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) | R + ε < ‖z.1 - ξ‖} := fun h ↦
    Measure.subset_compl_support_of_isOpen hO hμO h hz
  simpa only [mem_ofPred_eq, not_lt] using hzO


private theorem support_toMeasure_subset_closedBall_of_firstVariation (ξ : EuclideanSpace ℝ (Fin N)) (R ε : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (V : Varifold n U)
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hn : 0 < n) (hR : 0 ≤ R) (hε : 0 < ε)
    (hfin : IsFiniteMeasureOnCompacts V.toMeasure)
    (hcpt : IsCompact V.toMeasure.support)
    (hHloc : LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)) ↦ H z.1) (Prod.fst ⁻¹' (closedBall ξ R)ᶜ) V.toMeasure)
    (hH : ∀ X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 X →
      HasCompactSupport X → tsupport X ⊆ (closedBall ξ R)ᶜ →
      V.firstVariation X = -∫ z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)), inner ℝ (X z.1) (H z.1) ∂V.toMeasure)
    (hC : ∀ᵐ z ∂V.toMeasure, R < ‖z.1 - ξ‖ → (n : ℝ)⁻¹ * |inner ℝ (z.1 - ξ) (H z.1)| < 1) :
    V.toMeasure.support ⊆ {z | ‖z.1 - ξ‖ ≤ R + ε} := by
  obtain ⟨ζ, γ, hζ, hζK, hγ, hγnn, hγ0, hγpos, hX1, hXc, hXU⟩ :=
    exists_radial_cutoff_test_field (Prod.fst '' V.toMeasure.support) ξ R ε
      (hcpt.image continuous_fst) hR hε
  have hstar := integral_tangentialDivergence_radial_vector_field_of_firstVariation (W := (closedBall ξ R)ᶜ) V
    isClosed_closedBall.isOpen_compl hH hζ.contDiffOn hγ hX1 hXc hXU
  have hae : ∀ᵐ z ∂V.toMeasure, z.1 ∈ Prod.fst '' V.toMeasure.support := by
    filter_upwards [Measure.support_mem_ae] with z hz
    exact ⟨z, hz, rfl⟩
  have hkey : ∀ᵐ z ∂V.toMeasure, z.1 ∈ (closedBall ξ R)ᶜ →
      ζ z.1 = 1 ∧ gradient ζ z.1 = 0 := by
    filter_upwards [hae] with z hz _
    exact hζK z.1 hz
  have hL : ∫ z in (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n
        (EuclideanSpace ℝ (Fin N)))),
        (ζ z.1 * ((n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ *
          (1 - (if ‖z.1 - ξ‖ = 0 then 0 else
            ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2))) +
        γ ‖z.1 - ξ‖ * inner ℝ (z.1 - ξ) (z.2.starProjection (gradient ζ z.1)))
        ∂V.toMeasure =
      ∫ z in (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        ((n : ℝ) * γ ‖z.1 - ξ‖ + ‖z.1 - ξ‖ * deriv γ ‖z.1 - ξ‖ *
          (1 - (if ‖z.1 - ξ‖ = 0 then 0 else
            ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2))) ∂V.toMeasure := by
    refine setIntegral_congr_ae
      (isOpen_compl_iff.mpr isClosed_closedBall |>.measurableSet |>.prod MeasurableSet.univ) ?_
    filter_upwards [hkey] with z hz hzs
    obtain ⟨h1, h2⟩ := hz hzs.1
    simp only [h1, h2, map_zero, inner_zero_right, mul_zero, add_zero, one_mul]
  have hR' : ∫ z in (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n
        (EuclideanSpace ℝ (Fin N)))),
        inner ℝ ((ζ z.1 * γ ‖z.1 - ξ‖) • (z.1 - ξ)) (H z.1) ∂V.toMeasure =
      ∫ z in (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        γ ‖z.1 - ξ‖ * inner ℝ (z.1 - ξ) (H z.1) ∂V.toMeasure := by
    refine setIntegral_congr_ae
      (isOpen_compl_iff.mpr isClosed_closedBall |>.measurableSet |>.prod MeasurableSet.univ) ?_
    filter_upwards [hkey] with z hz hzs
    obtain ⟨h1, -⟩ := hz hzs.1
    simp only [h1, real_inner_smul_left, one_mul]
  have hout : ∀ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
      z.1 ∉ (closedBall ξ R)ᶜ →
      inner ℝ ((ζ z.1 * γ ‖z.1 - ξ‖) • (z.1 - ξ)) (H z.1) = 0 := by
    intro z hz
    have hzero : (ζ z.1 * γ ‖z.1 - ξ‖) • (z.1 - ξ) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y ↦ (ζ y * γ ‖y - ξ‖) • (y - ξ))
        (fun hmem ↦ hz (hXU hmem))
    rw [hzero, inner_zero_left]
  have hR'' : ∫ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
        inner ℝ ((ζ z.1 * γ ‖z.1 - ξ‖) • (z.1 - ξ)) (H z.1) ∂V.toMeasure =
      ∫ z in (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        inner ℝ ((ζ z.1 * γ ‖z.1 - ξ‖) • (z.1 - ξ)) (H z.1) ∂V.toMeasure :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
      (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) fun z hz ↦
      hout z fun h ↦ hz (by simp [h])).symm
  rw [hL, hR'', hR'] at hstar
  have hq' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
      (EuclideanSpace ℝ (Fin N)) ↦ (if ‖z.1 - ξ‖ = 0 then 0 else
        ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2)) V.toMeasure := by
    refine (aestronglyMeasurable_normalProjection_sq_div ξ V.toMeasure).congr ?_
    filter_upwards with z
    by_cases h : ‖z.1 - ξ‖ = 0 <;> simp [h]
  refine support_subset_closedBall_of_radial_identity V.toMeasure H
    (fun z ↦ (if ‖z.1 - ξ‖ = 0 then 0 else
      ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2)) γ ξ R ε hn hε hfin hcpt
    hHloc hq' (fun z ↦ ?_) hγ hγnn hγ0 hγpos hC ?_
  · by_cases h : ‖z.1 - ξ‖ = 0
    · simp [h]
    · rw [show (if ‖z.1 - ξ‖ = 0 then (0 : ℝ) else
          ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) =
        ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2 from by simp [h]]
      exact ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), div_le_one_of_le₀
        (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2)
        (sq_nonneg _)⟩
  · have hset : Prod.fst ⁻¹' (closedBall ξ R)ᶜ =
        (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
      ext z
      simp
    rw [hset]
    simpa only [div_eq_mul_inv] using hstar

private theorem mem_support_map_of_mem_support {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {f : α → β} (hf : Continuous f) (μ : Measure α) {z : α}
    (hz : z ∈ μ.support) : f z ∈ (μ.map f).support := by
  refine (Measure.mem_support_iff_forall (f z)).2 fun U hU ↦ ?_
  obtain ⟨V, hVU, hVopen, hfzV⟩ := mem_nhds_iff.1 hU
  have hV : 0 < (Measure.map f μ) V := by
    rw [Measure.map_apply hf.measurable hVopen.measurableSet]
    exact (Measure.mem_support_iff_forall z).1 hz (f ⁻¹' V)
      (hf.continuousAt (hVopen.mem_nhds hfzV))
  exact lt_of_lt_of_le hV (measure_mono hVU)

private theorem isFiniteMeasureOnCompacts_weight_of_univ
    (V : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))) :
    IsFiniteMeasureOnCompacts V.weight := by
  refine ⟨fun K hK ↦ ?_⟩
  have hK' : V.toMeasure (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) < ⊤ :=
    lt_top_iff_ne_top.mpr (V.finite_on_compact K hK (subset_univ K))
  rw [Varifold.weight, Measure.map_apply measurable_fst hK.measurableSet,
    show Prod.fst ⁻¹' K = K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
      from by ext z; simp]
  exact hK'

private theorem isFiniteMeasureOnCompacts_toMeasure_of_weight
    {U : Set (EuclideanSpace ℝ (Fin N))} (V : Varifold n U)
    (hfin : IsFiniteMeasureOnCompacts V.weight) : IsFiniteMeasureOnCompacts V.toMeasure := by
  refine ⟨fun K hK ↦ ?_⟩
  have hK' : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hle : V.toMeasure K ≤ V.weight (Prod.fst '' K) := by
    rw [Varifold.weight, Measure.map_apply measurable_fst hK'.measurableSet]
    exact measure_mono fun z hz ↦ ⟨z, hz, rfl⟩
  exact lt_of_le_of_lt hle (hfin.lt_top_of_isCompact hK')

private theorem isCompact_support_toMeasure_of_weight
    {U : Set (EuclideanSpace ℝ (Fin N))} (V : Varifold n U)
    (hcpt : IsCompact V.weight.support) : IsCompact V.toMeasure.support := by
  have hsub : V.toMeasure.support ⊆ (Prod.fst ⁻¹' V.weight.support :
      Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
    intro z hz
    exact mem_support_map_of_mem_support
      (f := (Prod.fst : EuclideanSpace ℝ (Fin N) ×
        Grassmannian n (EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N)))
      continuous_fst V.toMeasure hz
  have hc : IsCompact (Prod.fst ⁻¹' V.weight.support :
      Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
    have : Prod.fst ⁻¹' V.weight.support =
        V.weight.support ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
      ext z; simp
    rw [this]
    exact hcpt.prod (isCompact_univ : IsCompact (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))
  exact hc.of_isClosed_subset Measure.isClosed_support hsub

private theorem weight_support_subset_closedBall_add (ξ : EuclideanSpace ℝ (Fin N))
    (R ε : ℝ) {U : Set (EuclideanSpace ℝ (Fin N))} (V : Varifold n U)
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hn : 0 < n) (hR : 0 ≤ R) (hε : 0 < ε)
    (hfin : IsFiniteMeasureOnCompacts V.toMeasure)
    (hcpt : IsCompact V.toMeasure.support)
    (hHloc : LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)) ↦ H z.1) (Prod.fst ⁻¹' (closedBall ξ R)ᶜ) V.toMeasure)
    (hH : ∀ X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 X →
      HasCompactSupport X → tsupport X ⊆ (closedBall ξ R)ᶜ →
      V.firstVariation X = -∫ z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)), inner ℝ (X z.1) (H z.1) ∂V.toMeasure)
    (hC : ∀ᵐ z ∂V.toMeasure, R < ‖z.1 - ξ‖ → (n : ℝ)⁻¹ * |inner ℝ (z.1 - ξ) (H z.1)| < 1) :
    V.weight.support ⊆ closedBall ξ (R + ε) := by
  have hball := support_toMeasure_subset_closedBall_of_firstVariation ξ R ε V H hn hR hε hfin hcpt
    hHloc hH hC
  have hO : IsOpen {x : EuclideanSpace ℝ (Fin N) | R + ε < ‖x - ξ‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hzero : V.weight {x : EuclideanSpace ℝ (Fin N) | R + ε < ‖x - ξ‖} = 0 := by
    rw [Varifold.weight,
      Measure.map_apply (measurable_fst (β := Grassmannian n (EuclideanSpace ℝ (Fin N))))
        hO.measurableSet]
    refine measure_mono_null (fun z hz ↦ ?_) Measure.measure_compl_support
    simp only [mem_preimage, mem_ofPred_eq] at hz
    exact fun hzs ↦ (not_le_of_gt hz) (hball hzs)
  intro x hx
  by_contra hxb
  have hxO : x ∈ {x : EuclideanSpace ℝ (Fin N) | R + ε < ‖x - ξ‖} := by
    simpa only [mem_ofPred_eq, mem_closedBall, dist_eq_norm, not_le] using hxb
  exact (Measure.subset_compl_support_of_isOpen hO hzero) hxO hx

private theorem locallyIntegrableOn_comp_fst (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin N)) n)
    {U : Set (EuclideanSpace ℝ (Fin N))} {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (h : LocallyIntegrableOn H U V.weight) :
    LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ H z.1)
      (Prod.fst ⁻¹' U) V.toMeasure := by
  intro z hz
  have hxU : z.1 ∈ U := hz
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z.1 hxU
  refine ⟨Prod.fst ⁻¹' closedBall z.1 (ε / 2), ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      ((isOpen_ball.preimage continuous_fst).mem_nhds (by simp [hε]))
      (preimage_mono ball_subset_closedBall))
  · have hInt : IntegrableOn H (closedBall z.1 (ε / 2)) V.weight :=
      (h.mono_set (subset_trans (closedBall_subset_ball (by linarith)) hεU)).integrableOn_isCompact
        (isCompact_closedBall _ _)
    have hmap : V.weight.restrict (closedBall z.1 (ε / 2)) =
        (V.toMeasure.restrict (Prod.fst ⁻¹' closedBall z.1 (ε / 2))).map Prod.fst := by
      rw [RectifiableVarifold.weight, Measure.restrict_map measurable_fst
        (isCompact_closedBall _ _).measurableSet]
    rw [IntegrableOn] at hInt ⊢
    rw [hmap] at hInt
    exact hInt.comp_measurable measurable_fst

theorem support_subset_closedBall (ξ : EuclideanSpace ℝ (Fin N))
    (R : ℝ) (V : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hn : 0 < n) (hR : 0 ≤ R)
    (hcpt : IsCompact V.weight.support)
    (hHloc : LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)) ↦ H z.1) (Prod.fst ⁻¹' (closedBall ξ R)ᶜ) V.toMeasure)
    (hH : ∀ X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 X →
      HasCompactSupport X → tsupport X ⊆ (closedBall ξ R)ᶜ →
      V.firstVariation X = -∫ z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)), inner ℝ (X z.1) (H z.1) ∂V.toMeasure)
    (hC : ∀ᵐ z ∂V.toMeasure, R < ‖z.1 - ξ‖ → (n : ℝ)⁻¹ * |inner ℝ (z.1 - ξ) (H z.1)| < 1) :
    V.weight.support ⊆ closedBall ξ R := by
  have hfin : IsFiniteMeasureOnCompacts V.weight := isFiniteMeasureOnCompacts_weight_of_univ V
  have hfin' := isFiniteMeasureOnCompacts_toMeasure_of_weight V hfin
  have hcpt' := isCompact_support_toMeasure_of_weight V hcpt
  have hC' : ∀ᵐ z ∂V.toMeasure, R < ‖z.1 - ξ‖ → |inner ℝ (z.1 - ξ) (H z.1)| < (n : ℝ) := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    filter_upwards [hC] with z hz hzR
    have h1 := mul_lt_mul_of_pos_left (hz hzR) hpos
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at h1
    exact h1
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  exact le_of_forall_pos_le_add fun ε hε ↦ mem_closedBall.1
    (weight_support_subset_closedBall_add ξ R ε V H hn hR hε hfin' hcpt' hHloc hH hC hx)

theorem RectifiableVarifold.support_subset_closedBall (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin N)) n)
    (ξ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hn : 0 < n) (hR : 0 ≤ R) (hcpt : IsCompact V.support)
    (hHloc : LocallyIntegrableOn H (closedBall ξ R)ᶜ V.weight)
    (hH : ∀ X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 X →
      HasCompactSupport X → tsupport X ⊆ (closedBall ξ R)ᶜ →
      V.toVarifold.firstVariation X = -∫ z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)), inner ℝ (X z.1) (H z.1) ∂V.toMeasure)
    (hC : ∀ᵐ z ∂V.toMeasure, R < ‖z.1 - ξ‖ → (n : ℝ)⁻¹ * |inner ℝ (z.1 - ξ) (H z.1)| < 1) :
    V.support ⊆ closedBall ξ R := by
  have h : LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
      (EuclideanSpace ℝ (Fin N)) ↦ H z.1) (Prod.fst ⁻¹' (closedBall ξ R)ᶜ) V.toMeasure :=
    locallyIntegrableOn_comp_fst V (isClosed_closedBall.isOpen_compl) hHloc
  exact DifferentialGeometry.Analysis.GeometricMeasure.Varifold.support_subset_closedBall
    (V := V.toVarifold) ξ R H hn hR hcpt h hH hC

theorem RectifiableVarifold.support_subset_closedBall_of_hasMeanCurvature
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin N)) n)
    (ξ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hn : 0 < n) (hR : 0 ≤ R)
    (hH : (V.restrictOpen (U := (closedBall ξ R)ᶜ)
      isClosed_closedBall.isOpen_compl).hasMeanCurvature H)
    (hC : ∀ᵐ x ∂V.weight, x ∈ (closedBall ξ R)ᶜ → (n : ℝ)⁻¹ * |inner ℝ (H x) (x - ξ)| < 1)
    (hcpt : IsCompact V.support) :
    V.support ⊆ closedBall ξ R := by
  have hU : IsOpen (closedBall ξ R)ᶜ := isClosed_closedBall.isOpen_compl
  have hw : (V.restrictOpen hU).weight = V.weight.restrict (closedBall ξ R)ᶜ := by
    change (V.toMeasure.restrict ((closedBall ξ R)ᶜ ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).map Prod.fst =
      (V.toMeasure.map Prod.fst).restrict (closedBall ξ R)ᶜ
    rw [Measure.restrict_map measurable_fst hU.measurableSet, prod_univ]
  have hHm : AEStronglyMeasurable H (V.weight.restrict (closedBall ξ R)ᶜ) := by
    have h := hH.1.aestronglyMeasurable
    rwa [hw, Measure.restrict_restrict_of_subset subset_rfl] at h
  have hHloc : LocallyIntegrableOn H (closedBall ξ R)ᶜ V.weight :=
    hH.1.mono_measure' (le_of_eq (by rw [hw, Measure.restrict_restrict_of_subset subset_rfl]))
  refine V.support_subset_closedBall ξ R H hn hR hcpt hHloc ?_ ?_
  · intro X hX hXc hXU
    have hdiv : (V.restrictOpen hU).firstVariation X = V.toVarifold.firstVariation X := by
      change ∫ z in (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
          tangentialDivergence X z.1 z.2 ∂V.toMeasure =
        ∫ z, tangentialDivergence X z.1 z.2 ∂V.toMeasure
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      refine Function.notMem_support.mp fun hzs => hz ?_
      exact ⟨hXU (support_tangentialDivergence_subset X hzs).1, mem_univ _⟩
    have hint : ∫ x, inner ℝ (X x) (H x) ∂(V.restrictOpen hU).weight =
        ∫ z, inner ℝ (X z.1) (H z.1) ∂V.toMeasure := by
      have hm : AEStronglyMeasurable (fun x => inner ℝ (X x) (H x))
          (V.restrictOpen hU).weight := by
        rw [hw]
        exact continuous_inner.comp_aestronglyMeasurable
          (hX.continuous.aestronglyMeasurable.prodMk hHm)
      rw [Varifold.weight] at hm ⊢
      rw [integral_map measurable_fst.aemeasurable hm]
      change ∫ z in (closedBall ξ R)ᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
          inner ℝ (X z.1) (H z.1) ∂V.toMeasure = _
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hX0 : X z.1 = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hz ⟨hXU h, mem_univ _⟩
      rw [hX0, inner_zero_left]
    rw [← hdiv, ← hint]
    exact hH.2 ⟨X, hX, hXc, hXU⟩
  · filter_upwards [ae_of_ae_map (μ := V.toMeasure) measurable_fst.aemeasurable hC]
      with z hz hzR
    rw [real_inner_comm]
    exact hz (by simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using hzR)

private theorem exists_closedBall_superset_of_notMem_convexHull {K : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N)} (hN : 0 < N) (hK : IsCompact K)
    (hy : y ∉ convexHull ℝ K) :
    ∃ c : EuclideanSpace ℝ (Fin N), ∃ R : ℝ, 0 ≤ R ∧ K ⊆ closedBall c R ∧
      y ∉ closedBall c R := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨c, hc⟩ := exists_ne y
    refine ⟨c, 0, le_rfl, by simp [hKe], ?_⟩
    rw [closedBall_zero, mem_singleton_iff]
    exact hc.symm
  · have hcomp : IsCompact (convexHull ℝ K) :=
      DifferentialGeometry.Analysis.Convex.isCompact_convexHull_of_isCompact hK
    obtain ⟨z₀, hz₀, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne.convexHull
      hcomp.isComplete (convex_convexHull ℝ K) y
    have hvar := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ K) hz₀).1 hmin
    have hη : 0 < ‖y - z₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (h ▸ hz₀))
    obtain ⟨D, hD, hKD⟩ := hK.isBounded.subset_ball_lt 0 z₀
    set t : ℝ := (D ^ 2 + 1) / ‖y - z₀‖ ^ 2
    have ht : 0 < t := by positivity
    have htη : t * ‖y - z₀‖ ^ 2 = D ^ 2 + 1 := div_mul_cancel₀ _ (by positivity)
    set R : ℝ := Real.sqrt (D ^ 2 + t ^ 2 * ‖y - z₀‖ ^ 2)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = D ^ 2 + t ^ 2 * ‖y - z₀‖ ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨z₀ - t • (y - z₀), R, hR, fun x hx ↦ ?_, ?_⟩
    · have hxD : ‖x - z₀‖ < D := by simpa only [mem_ball, dist_eq_norm] using hKD hx
      have hi : inner ℝ (x - z₀) (y - z₀) ≤ 0 := by
        rw [real_inner_comm]
        exact hvar x (subset_convexHull ℝ K hx)
      have heq : x - (z₀ - t • (y - z₀)) = (x - z₀) + t • (y - z₀) := by abel
      have hsq : ‖x - (z₀ - t • (y - z₀))‖ ^ 2 ≤ R ^ 2 := by
        rw [heq, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht, hR2]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hi, norm_nonneg (x - z₀)]
      rw [mem_closedBall, dist_eq_norm]
      nlinarith [norm_nonneg (x - (z₀ - t • (y - z₀)))]
    · have heq : y - (z₀ - t • (y - z₀)) = (1 + t) • (y - z₀) := by module
      rw [mem_closedBall, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), not_le]
      nlinarith [sq_nonneg ((1 + t) * ‖y - z₀‖ + R)]

private theorem support_subset_convexHull_of_le (V : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))))
    (K : Set (EuclideanSpace ℝ (Fin N))) (hn : 0 < n) (hnN : n ≤ N) (hK : IsCompact K)
    (hcpt : IsCompact V.weight.support)
    (hstat : ∀ X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 X →
      HasCompactSupport X → tsupport X ⊆ Kᶜ → V.firstVariation X = 0) :
    V.weight.support ⊆ convexHull ℝ K := by
  have hfin := isFiniteMeasureOnCompacts_weight_of_univ V
  intro y hy
  by_contra hyK
  obtain ⟨c, R, hR, hKc, hyc⟩ :=
    exists_closedBall_superset_of_notMem_convexHull (N := N) (lt_of_lt_of_le hn hnN) hK hyK
  have hW : IsOpen (closedBall c R)ᶜ := isClosed_closedBall.isOpen_compl
  have hsub : (closedBall c R)ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hKc
  have hH : ∀ X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 X →
      HasCompactSupport X → tsupport X ⊆ (closedBall c R)ᶜ →
      V.firstVariation X = -∫ z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)), inner ℝ (X z.1) (0 : EuclideanSpace ℝ (Fin N))
        ∂V.toMeasure := by
    intro X hX hXc hXW
    rw [hstat X hX hXc (hXW.trans hsub)]
    simp
  have hHloc : LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
      (EuclideanSpace ℝ (Fin N)) ↦ (0 : EuclideanSpace ℝ (Fin N)))
      (Prod.fst ⁻¹' (closedBall c R)ᶜ) V.toMeasure := by
    simpa using locallyIntegrableOn_zero (μ := V.toMeasure)
      (s := Prod.fst ⁻¹' (closedBall c R)ᶜ)
  have hq := aestronglyMeasurable_normalProjection_sq_div c V.toMeasure
  have hC : ∀ᵐ z ∂V.toMeasure, R < ‖z.1 - c‖ →
      (n : ℝ)⁻¹ * |inner ℝ (z.1 - c) (0 : EuclideanSpace ℝ (Fin N))| < 1 := by
    filter_upwards with z _
    simp
  have hyball : y ∈ closedBall c R := by
    have hball := support_subset_closedBall (N := N) (ξ := c) (R := R) (V := V)
      (H := fun _ ↦ 0) hn hR hcpt hHloc hH hC
    exact hball hy
  exact hyc hyball


theorem support_subset_closedBall_of_hasMeanCurvature (ξ : EuclideanSpace ℝ (Fin N))
    (R : ℝ) (V : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))))
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hn : 0 < n) (hR : 0 ≤ R)
    (hcpt : IsCompact V.weight.support)
    (hH : V.hasMeanCurvature H)
    (hHloc : LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n
        (EuclideanSpace ℝ (Fin N)) ↦ H z.1) (Prod.fst ⁻¹' (closedBall ξ R)ᶜ) V.toMeasure)
    (hC : ∀ᵐ z ∂V.toMeasure, R < ‖z.1 - ξ‖ → (n : ℝ)⁻¹ * |inner ℝ (z.1 - ξ) (H z.1)| < 1) :
    V.weight.support ⊆ closedBall ξ R := by
  refine support_subset_closedBall ξ R V H hn hR hcpt hHloc ?_ hC
  intro X hX hXc hXW
  have hmap : (∫ x : EuclideanSpace ℝ (Fin N), inner ℝ (X x) (H x) ∂V.weight) =
      ∫ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
        inner ℝ (X z.1) (H z.1) ∂V.toMeasure := by
    rw [Varifold.weight]
    refine integral_map (μ := V.toMeasure) (φ := Prod.fst) (G := ℝ)
      measurable_fst.aemeasurable ?_
    obtain ⟨g, hg, hHg⟩ := hH.1.aestronglyMeasurable
    refine ⟨fun x : EuclideanSpace ℝ (Fin N) ↦ inner ℝ (X x) (g x), ?_, ?_⟩
    · exact (continuous_inner.measurable.comp
        (hX.continuous.measurable.prodMk hg.measurable)).stronglyMeasurable
    · filter_upwards [show H =ᵐ[V.weight] g from by simpa using hHg] with x hx
      rw [hx]
  rw [hH.2 ⟨X, hX, hXc, (subset_univ _ : tsupport X ⊆ univ)⟩, hmap]


theorem support_subset_convexHull {ℓ : ℕ} (V : Varifold n (univ : Set (EuclideanSpace ℝ (Fin (n + ℓ)))))
    (K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (hn : 0 < n) (hK : IsCompact K)
    (hcpt : IsCompact V.weight.support)
    (hstat : ∀ X : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)), ContDiff ℝ 1 X →
      HasCompactSupport X → tsupport X ⊆ Kᶜ → V.firstVariation X = 0) :
    V.weight.support ⊆ convexHull ℝ K :=
  support_subset_convexHull_of_le (N := n + ℓ) V K hn (Nat.le_add_right n ℓ) hK hcpt hstat

theorem support_eq_empty_of_isStationary {ℓ : ℕ}
    (V : Varifold n (univ : Set (EuclideanSpace ℝ (Fin (n + ℓ)))))
    (hn : 0 < n) (hcpt : IsCompact V.weight.support) (hstat : V.isStationary) :
    V.weight.support = ∅ := by
  have h := support_subset_convexHull (ℓ := ℓ) V (∅ : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    hn isCompact_empty hcpt fun X hX hXc hXW => (V.isStationary_iff).mp hstat X hX hXc (hXW.trans (subset_univ _))
  simpa using h

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
