/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Weighted
public import DifferentialGeometry.Analysis.GeometricMeasure.Coarea.SubmanifoldCoarea
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Coarea

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation

private theorem chart_slice_lintegral : ∀ (m k N : ℕ) (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)) (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)) (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + k))) (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))), ContDiffOn ℝ 1 ψ Φ.source → InjOn ψ Φ.source → ContDiffOn ℝ 1 Φ.symm Φ.target → (∀ u ∈ Φ.source, (Φ u).fst = G u) → ∀ B ⊆ Φ.source, MeasurableSet B → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, (∀ (V : Set (EuclideanSpace ℝ (Fin k))) (χ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin N)), IsOpen V → ContDiffOn ℝ 1 χ V → InjOn χ V → ∀ S ⊆ V, MeasurableSet S → ∫⁻ x in χ '' S, φ x ∂μHE[k] = ∫⁻ z in S, φ (χ z) * ENNReal.ofReal ((fderiv ℝ χ z).toLinearMap.normDet)) → ∀ y : EuclideanSpace ℝ (Fin m), ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k] = ∫⁻ z : EuclideanSpace ℝ (Fin k), (Φ '' B).indicator (fun w ↦ φ (ψ (Φ.symm w)) * ENNReal.ofReal (((fderiv ℝ (ψ ∘ Φ.symm) w).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))))).toLinearMap.normDet)) (WithLp.toLp 2 (y, z)) := by
  intro m k N ψ G Φ hψ hinj hΦs hfst B hB hBm φ hAF y
  classical
  set j : EuclideanSpace ℝ (Fin k) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k)))
  let ι : EuclideanSpace ℝ (Fin k) → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) := fun z ↦ WithLp.toLp 2 (y, z)
  have hιd : ∀ z, HasFDerivAt ι j z := by
    intro z
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ (y, z)) (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))) z :=
      hasFDerivAt_prodMk_right y z
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.hasFDerivAt.comp z h1
  have hιcd : ContDiff ℝ 1 ι :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  have hιc : Continuous ι := hιcd.continuous
  have hιinj : Function.Injective ι := by
    intro z₁ z₂ h
    simpa [ι] using congrArg WithLp.snd h
  have hB' : MeasurableSet (Φ '' B) :=
    hBm.image_of_continuousOn_injOn (Φ.continuousOn.mono hB) (Φ.injOn.mono hB)
  have hB'Ω : Φ '' B ⊆ Φ.target := by
    rintro _ ⟨u, hu, rfl⟩
    exact Φ.map_source (hB hu)
  have hV : IsOpen (ι ⁻¹' Φ.target) := Φ.open_target.preimage hιc
  have hS : MeasurableSet (ι ⁻¹' (Φ '' B)) := hιc.measurable hB'
  have hSV : ι ⁻¹' (Φ '' B) ⊆ ι ⁻¹' Φ.target := fun z hz ↦ hB'Ω hz
  let χ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin N) := fun z ↦ ψ (Φ.symm (ι z))
  have hχ : ContDiffOn ℝ 1 χ (ι ⁻¹' Φ.target) := by
    have h1 : ContDiffOn ℝ 1 (fun z ↦ Φ.symm (ι z)) (ι ⁻¹' Φ.target) :=
      hΦs.comp hιcd.contDiffOn (fun z hz ↦ hz)
    exact hψ.comp h1 (fun z hz ↦ Φ.map_target hz)
  have hχi : InjOn χ (ι ⁻¹' Φ.target) := by
    intro z₁ h₁ z₂ h₂ h
    exact hιinj (Φ.symm.injOn h₁ h₂ (hinj (Φ.map_target h₁) (Φ.map_target h₂) h))
  have himg : ψ '' (B ∩ G ⁻¹' {y}) = χ '' (ι ⁻¹' (Φ '' B)) := by
    ext x
    constructor
    · rintro ⟨u, ⟨huB, huG⟩, rfl⟩
      have hfu : (Φ u).fst = y := (hfst u (hB huB)).trans huG
      have hιu : ι (Φ u).snd = Φ u := by
        change WithLp.toLp 2 (y, (Φ u).snd) = Φ u
        rw [← hfu]
        rfl
      refine ⟨(Φ u).snd, ?_, ?_⟩
      · change ι (Φ u).snd ∈ Φ '' B
        rw [hιu]
        exact ⟨u, huB, rfl⟩
      · change ψ (Φ.symm (ι (Φ u).snd)) = ψ u
        rw [hιu, Φ.left_inv (hB huB)]
    · rintro ⟨z, ⟨u, huB, hu⟩, rfl⟩
      refine ⟨u, ⟨huB, ?_⟩, ?_⟩
      · change G u = y
        rw [← hfst u (hB huB), hu]
        rfl
      · change ψ u = ψ (Φ.symm (ι z))
        rw [← hu, Φ.left_inv (hB huB)]
  have hderiv : ∀ z ∈ ι ⁻¹' Φ.target, fderiv ℝ χ z = (fderiv ℝ (ψ ∘ Φ.symm) (ι z)).comp j := by
    intro z hz
    have hΦsd : DifferentiableAt ℝ Φ.symm (ι z) :=
      (hΦs.differentiableOn one_ne_zero _ hz).differentiableAt (Φ.open_target.mem_nhds hz)
    have hψd : DifferentiableAt ℝ ψ (Φ.symm (ι z)) :=
      (hψ.differentiableOn one_ne_zero _ (Φ.map_target hz)).differentiableAt
        (Φ.open_source.mem_nhds (Φ.map_target hz))
    have hχeq : χ = (ψ ∘ Φ.symm) ∘ ι := rfl
    rw [hχeq, fderiv_comp z (hψd.comp (ι z) hΦsd) (hιd z).differentiableAt, (hιd z).fderiv]
  rw [himg, hAF (ι ⁻¹' Φ.target) χ hV hχ hχi (ι ⁻¹' (Φ '' B)) hSV hS, ← lintegral_indicator hS]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ ι ⁻¹' (Φ '' B)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show WithLp.toLp 2 (y, z) ∈ Φ '' B from hz),
      hderiv z (hSV hz)]
  · rw [Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (show WithLp.toLp 2 (y, z) ∉ Φ '' B from hz)]
private theorem chart_integrand_tonelli : ∀ (m k N : ℕ) (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)) (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + k))) (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))), ContinuousOn ψ Φ.source → ∀ B ⊆ Φ.source, MeasurableSet B → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ → Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ z : EuclideanSpace ℝ (Fin k), (Φ '' B).indicator (fun w ↦ φ (ψ (Φ.symm w)) * ENNReal.ofReal (((fderiv ℝ (ψ ∘ Φ.symm) w).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))))).toLinearMap.normDet)) (WithLp.toLp 2 (y, z))) ∧ ∫⁻ w, (Φ '' B).indicator (fun w ↦ φ (ψ (Φ.symm w)) * ENNReal.ofReal (((fderiv ℝ (ψ ∘ Φ.symm) w).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))))).toLinearMap.normDet)) w = ∫⁻ y : EuclideanSpace ℝ (Fin m), ∫⁻ z : EuclideanSpace ℝ (Fin k), (Φ '' B).indicator (fun w ↦ φ (ψ (Φ.symm w)) * ENNReal.ofReal (((fderiv ℝ (ψ ∘ Φ.symm) w).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))))).toLinearMap.normDet)) (WithLp.toLp 2 (y, z)) := by
  intro m k N ψ Φ hψ B hB hBm φ hφ
  classical
  set j : EuclideanSpace ℝ (Fin k) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k)))
  have hB' : MeasurableSet (Φ '' B) :=
    hBm.image_of_continuousOn_injOn (Φ.continuousOn.mono hB) (Φ.injOn.mono hB)
  have hB'Ω : Φ '' B ⊆ Φ.target := by
    rintro _ ⟨u, hu, rfl⟩
    exact Φ.map_source (hB hu)
  have hρ : ContinuousOn (ψ ∘ Φ.symm) Φ.target :=
    hψ.comp Φ.continuousOn_symm (fun w hw ↦ Φ.map_target hw)
  have hρm : Measurable (Φ.target.piecewise (ψ ∘ Φ.symm) (fun _ ↦ 0)) :=
    hρ.measurable_piecewise continuousOn_const Φ.open_target.measurableSet
  have hnd : Continuous (fun M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ M.toLinearMap.normDet) := by
    have heq : (fun M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ M.toLinearMap.normDet) =
        fun M ↦ Real.sqrt ((M.adjoint ∘L M).det) := by
      funext M
      rw [← M.normDet_sq]
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using (Real.sqrt_sq M.normDet_nonneg).symm
    rw [heq]
    exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
      (Continuous.clm_comp ContinuousLinearMap.adjoint.continuous continuous_id))
  have ha : Measurable
      (fun w ↦ ENNReal.ofReal (((fderiv ℝ (ψ ∘ Φ.symm) w).comp j).toLinearMap.normDet)) :=
    ENNReal.measurable_ofReal.comp
      ((hnd.comp (continuous_id.clm_comp continuous_const)).measurable.comp (measurable_fderiv ℝ _))
  have hFeq : (Φ '' B).indicator (fun w ↦ φ (ψ (Φ.symm w)) *
        ENNReal.ofReal (((fderiv ℝ (ψ ∘ Φ.symm) w).comp j).toLinearMap.normDet)) =
      (Φ '' B).indicator (fun w ↦ φ (Φ.target.piecewise (ψ ∘ Φ.symm) (fun _ ↦ 0) w) *
        ENNReal.ofReal (((fderiv ℝ (ψ ∘ Φ.symm) w).comp j).toLinearMap.normDet)) := by
    apply Set.indicator_congr
    intro w hw
    simp only [Set.piecewise_eq_of_mem _ _ _ (hB'Ω hw), Function.comp_apply]
  have hFm : Measurable ((Φ '' B).indicator (fun w ↦ φ (ψ (Φ.symm w)) *
      ENNReal.ofReal (((fderiv ℝ (ψ ∘ Φ.symm) w).comp j).toLinearMap.normDet))) := by
    rw [hFeq]
    exact ((hφ.comp hρm).mul ha).indicator hB'
  have hmp := WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))
  have hFp := hFm.comp (WithLp.measurable_toLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))
  refine ⟨hFp.lintegral_prod_right', ?_⟩
  rw [← hmp.lintegral_comp hFm, Measure.volume_eq_prod]
  exact lintegral_prod _ hFp.aemeasurable
private theorem chart_pointwise_jacobian : ∀ (m k N : ℕ) (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)) (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)) (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + k))) (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))), ContDiffOn ℝ 1 ψ Φ.source → ContDiffOn ℝ 1 Φ Φ.source → ContDiffOn ℝ 1 Φ.symm Φ.target → (∀ u ∈ Φ.source, (Φ u).fst = G u) → (∀ (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (T : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) (E : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + k))), Function.Bijective T → (∀ v, (T v).fst = Γ v) → (∀ z, T (E z) = WithLp.toLp 2 (0, z)) → (A ∘ₗ E).normDet * T.normDet = (A ∘ₗ (LinearMap.ker Γ).subtype).normDet * (LinearMap.adjoint Γ).normDet) → ∀ u ∈ Φ.source, ((fderiv ℝ (ψ ∘ Φ.symm) (Φ u)).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))))).toLinearMap.normDet * (fderiv ℝ Φ u).toLinearMap.normDet = ((fderiv ℝ ψ u).toLinearMap ∘ₗ (LinearMap.ker (fderiv ℝ G u).toLinearMap).subtype).normDet * (LinearMap.adjoint (fderiv ℝ G u).toLinearMap).normDet := by
  intro m k N ψ G Φ hψ hΦ hΦs hfst hFJ u hu
  set j : EuclideanSpace ℝ (Fin k) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k)))
  have hw : Φ u ∈ Φ.target := Φ.map_source hu
  have hleft : Φ.symm (Φ u) = u := Φ.left_inv hu
  have hΦd : DifferentiableAt ℝ Φ u :=
    (hΦ.differentiableOn one_ne_zero u hu).differentiableAt (Φ.open_source.mem_nhds hu)
  have hΦsd : DifferentiableAt ℝ Φ.symm (Φ u) :=
    (hΦs.differentiableOn one_ne_zero _ hw).differentiableAt (Φ.open_target.mem_nhds hw)
  have hψd : DifferentiableAt ℝ ψ u :=
    (hψ.differentiableOn one_ne_zero u hu).differentiableAt (Φ.open_source.mem_nhds hu)
  set T := fderiv ℝ Φ u
  set Λ := fderiv ℝ Φ.symm (Φ u)
  have hLT : Λ.comp T = ContinuousLinearMap.id ℝ _ := by
    have h1 : HasFDerivAt (Φ.symm ∘ Φ) (Λ.comp T) u := hΦsd.hasFDerivAt.comp u hΦd.hasFDerivAt
    have h2 : HasFDerivAt (Φ.symm ∘ Φ) (ContinuousLinearMap.id ℝ _) u := by
      apply (hasFDerivAt_id u).congr_of_eventuallyEq
      filter_upwards [Φ.open_source.mem_nhds hu] with x hx
      exact Φ.left_inv hx
    exact h1.unique h2
  have hTL : T.comp Λ = ContinuousLinearMap.id ℝ _ := by
    have hΦd' : HasFDerivAt Φ T (Φ.symm (Φ u)) := by rw [hleft]; exact hΦd.hasFDerivAt
    have h1 : HasFDerivAt (Φ ∘ Φ.symm) (T.comp Λ) (Φ u) := hΦd'.comp (Φ u) hΦsd.hasFDerivAt
    have h2 : HasFDerivAt (Φ ∘ Φ.symm) (ContinuousLinearMap.id ℝ _) (Φ u) := by
      apply (hasFDerivAt_id (Φ u)).congr_of_eventuallyEq
      filter_upwards [Φ.open_target.mem_nhds hw] with x hx
      exact Φ.right_inv hx
    exact h1.unique h2
  have hbij : Function.Bijective (T : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) := by
    constructor
    · intro v v' h
      have h' : Λ (T v) = Λ (T v') := congrArg Λ h
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hLT] at h'
      simpa using h'
    · intro p
      refine ⟨Λ p, ?_⟩
      change T (Λ p) = p
      rw [← ContinuousLinearMap.comp_apply, hTL]
      rfl
  have hG : fderiv ℝ G u = (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).comp T := by
    have heq : G =ᶠ[𝓝 u] (fun x ↦ (Φ x).fst) := by
      filter_upwards [Φ.open_source.mem_nhds hu] with x hx
      exact (hfst x hx).symm
    rw [heq.fderiv_eq]
    exact ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).hasFDerivAt.comp u hΦd.hasFDerivAt).fderiv
  have hfstT : ∀ v, ((T : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) v).fst =
      (fderiv ℝ G u : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) v := by
    intro v
    rw [hG]
    rfl
  let E : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + k)) := ((Λ.comp j : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (m + k))) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + k)))
  have hE : ∀ z, (T : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) (E z) = WithLp.toLp 2 (0, z) := by
    intro z
    change T (Λ (j z)) = _
    rw [← ContinuousLinearMap.comp_apply, hTL]
    rfl
  have hchain : fderiv ℝ (ψ ∘ Φ.symm) (Φ u) = (fderiv ℝ ψ u).comp Λ := by
    have hψd' : DifferentiableAt ℝ ψ (Φ.symm (Φ u)) := by rw [hleft]; exact hψd
    rw [fderiv_comp (Φ u) hψd' hΦsd, hleft]
  rw [hchain]
  exact hFJ (fderiv ℝ ψ u) (fderiv ℝ G u) T E hbij hfstT hE
theorem lintegral_image_eq_lintegral_mul_normDet : ∀ (k N : ℕ) (V : Set (EuclideanSpace ℝ (Fin k)))
    (χ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin N)), IsOpen V → ContDiffOn ℝ 1 χ V → InjOn χ V → ∀ S ⊆ V, MeasurableSet S →
    ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, ∫⁻ x in χ '' S, φ x ∂μHE[k] =
      ∫⁻ z in S, φ (χ z) * ENNReal.ofReal ((fderiv ℝ χ z).toLinearMap.normDet) := by
  intro k N V χ hV hχ hinj S hSV hS φ
  have hd : ∀ z ∈ S, DifferentiableAt ℝ χ z := fun z hz ↦
    (hχ.differentiableOn one_ne_zero z (hSV hz)).differentiableAt (hV.mem_nhds (hSV hz))
  have hR := AreaFormula.measurableSet_regularSet χ
  have hnull : μHE[k] (χ '' (S \ AreaFormula.regularSet χ)) = 0 := by
    have h := AreaFormula.area_image_eq_zero_of_critical (hS.diff hR) (fun z hz ↦ hd z hz.1)
      fun z hz hz' ↦ hz.2 ⟨hd z hz.1, hz'⟩
    rwa [finrank_euclideanSpace_fin] at h
  have himg : χ '' S =ᵐ[μHE[k]] χ '' (S ∩ AreaFormula.regularSet χ) := by
    refine ae_eq_set.mpr ⟨measure_mono_null ?_ hnull, ?_⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun hr ↦ hn ⟨x, ⟨hx, hr⟩, rfl⟩⟩, rfl⟩
    · rw [sdiff_eq_empty.mpr (image_mono inter_subset_left), measure_empty]
  have harea := AreaFormula.weighted_area_formula_volume_of_injective_derivative (hS.inter hR)
    (fun z hz ↦ hz.2.1) (fun z hz ↦ hz.2.2) (hinj.mono (inter_subset_left.trans hSV)) φ
  rw [finrank_euclideanSpace_fin] at harea
  have hzero : ∫⁻ z in S \ AreaFormula.regularSet χ,
      φ (χ z) * ENNReal.ofReal ((fderiv ℝ χ z).toLinearMap.normDet) = 0 := by
    refine setLIntegral_eq_zero (hS.diff hR) fun z hz ↦ ?_
    have h0 := (AreaFormula.areaJacobian_eq_zero_iff_not_injective χ z).2
      fun hz' ↦ hz.2 ⟨hd z hz.1, hz'⟩
    rw [AreaFormula.areaJacobian] at h0
    simp [h0]
  rw [setLIntegral_congr himg, harea, ← lintegral_inter_add_sdiff _ S hR, hzero, add_zero]
  exact setLIntegral_congr_fun (hS.inter hR) fun z _ ↦ mul_comm _ _
private theorem flat_normDet_block : ∀ (m k : ℕ) (Γ : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (S : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) (T : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))), Function.Surjective Γ → (∀ v, (T v).fst = Γ v) → (∀ v, (T v).snd = S v) → T.normDet = (Γ.domRestrict (LinearMap.ker Γ)ᗮ).normDet * (S ∘ₗ (LinearMap.ker Γ).subtype).normDet := by
  intro m k Γ S T hΓ hfst hsnd
  have hK : finrank ℝ (LinearMap.ker Γ) = k := by
    have h := LinearMap.finrank_range_add_finrank_ker Γ
    rw [LinearMap.range_eq_top.mpr hΓ, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h
    omega
  have hKp : finrank ℝ (LinearMap.ker Γ)ᗮ = m := by
    have h := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker Γ)
    rw [hK, finrank_euclideanSpace_fin] at h
    omega
  let c : WithLp 2 ((LinearMap.ker Γ)ᗮ × LinearMap.ker Γ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + k)) :=
    ((LinearMap.ker Γ).orthogonalDecomposition.trans
      (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _)).symm
  have hc : ∀ p, c p = (p.fst : EuclideanSpace ℝ (Fin (m + k))) + (p.snd : EuclideanSpace ℝ (Fin (m + k))) := by
    intro p
    change ((p.snd : EuclideanSpace ℝ (Fin (m + k))) + (p.fst : EuclideanSpace ℝ (Fin (m + k)))) = _
    exact add_comm _ _
  have hTc : (T ∘ₗ c.toLinearEquiv.toLinearMap).normDet = T.normDet := by
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ c.toLinearEquiv.finrank_eq,
      show c.toLinearEquiv.toLinearMap.normDet = 1 from c.toLinearIsometry.normDet_eq_one,
      mul_one]
  let β₁ : OrthonormalBasis (Fin m) ℝ (LinearMap.ker Γ)ᗮ :=
    (stdOrthonormalBasis ℝ (LinearMap.ker Γ)ᗮ).reindex (finCongr hKp)
  let β₂ : OrthonormalBasis (Fin k) ℝ (LinearMap.ker Γ) :=
    (stdOrthonormalBasis ℝ (LinearMap.ker Γ)).reindex (finCongr hK)
  let γ₁ := EuclideanSpace.basisFun (Fin m) ℝ
  let γ₂ := EuclideanSpace.basisFun (Fin k) ℝ
  have hmat : LinearMap.toMatrix (β₁.prod β₂).toBasis (γ₁.prod γ₂).toBasis
      (T ∘ₗ c.toLinearEquiv.toLinearMap) =
      Matrix.fromBlocks
        (LinearMap.toMatrix β₁.toBasis γ₁.toBasis (Γ.domRestrict (LinearMap.ker Γ)ᗮ)) 0
        (LinearMap.toMatrix β₁.toBasis γ₂.toBasis (S.domRestrict (LinearMap.ker Γ)ᗮ))
        (LinearMap.toMatrix β₂.toBasis γ₂.toBasis (S ∘ₗ (LinearMap.ker Γ).subtype)) := by
    have hc' : ∀ x, c.toLinearEquiv x = c x := fun _ => rfl
    ext (i | i) (j | j) <;>
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.prod_apply,
        OrthonormalBasis.repr_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        LinearMap.comp_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        WithLp.prod_inner_apply, LinearMap.domRestrict_apply, Submodule.subtype_apply] <;>
      simp [hc', hc, hfst, hsnd]
  rw [← hTc, LinearMap.normDet_eq_norm_det_toMatrix _ (β₁.prod β₂) (γ₁.prod γ₂), hmat,
    Matrix.det_fromBlocks_zero₁₂, norm_mul,
    ← LinearMap.normDet_eq_norm_det_toMatrix _ β₁ γ₁,
    ← LinearMap.normDet_eq_norm_det_toMatrix _ β₂ γ₂]
private theorem flat_normDet_section : ∀ (n k N : ℕ) (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) (E : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)), Module.finrank ℝ K = k → (∀ z, E z ∈ K) → (∀ z, S (E z) = z) → (A ∘ₗ E).normDet * (S ∘ₗ K.subtype).normDet = (A ∘ₗ K.subtype).normDet := by
  intro n k N A K S E hK hEK hSE
  let E' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] K := E.codRestrict K hEK
  have hAE : A ∘ₗ E = (A ∘ₗ K.subtype) ∘ₗ E' := rfl
  have hSE' : (S ∘ₗ K.subtype) ∘ₗ E' = LinearMap.id := LinearMap.ext hSE
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin k)) = finrank ℝ K := by rw [finrank_euclideanSpace_fin, hK]
  have h4 := LinearMap.normDet_comp_of_finrank_eq E' (A ∘ₗ K.subtype) hdim
  have h5 := LinearMap.normDet_comp_of_finrank_eq E' (S ∘ₗ K.subtype) hdim
  rw [hSE', LinearMap.normDet_id] at h5
  rw [hAE, h4, mul_right_comm, mul_assoc, ← h5, mul_one]
private theorem flat_jacobian_identity : ∀ (m k N : ℕ) (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (Γ : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (T : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))
    (E : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + k))), Function.Bijective T → (∀ v, (T v).fst = Γ v) →
    (∀ z, T (E z) = WithLp.toLp 2 (0, z)) →
    (A ∘ₗ E).normDet * T.normDet =
      (A ∘ₗ (LinearMap.ker Γ).subtype).normDet * (LinearMap.adjoint Γ).normDet := by
  intro m k N A Γ T E hT hfst hE
  have hΓ : Function.Surjective Γ := by
    intro y
    obtain ⟨v, hv⟩ := hT.2 (WithLp.toLp 2 (y, 0))
    exact ⟨v, by rw [← hfst, hv, WithLp.toLp_fst]⟩
  have hK : finrank ℝ (LinearMap.ker Γ) = k := by
    have h := LinearMap.finrank_range_add_finrank_ker Γ
    rw [LinearMap.range_eq_top.mpr hΓ, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨S, hsnd⟩ : ∃ S : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k), ∀ v, (T v).snd = S v :=
    ⟨WithLp.sndₗ 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k)) ∘ₗ T, fun v ↦ rfl⟩
  have hEK : ∀ z, E z ∈ LinearMap.ker Γ := by
    intro z
    rw [LinearMap.mem_ker, ← hfst, hE, WithLp.toLp_fst]
  have hSE : ∀ z, S (E z) = z := by
    intro z
    rw [← hsnd, hE, WithLp.toLp_snd]
  have hsec := flat_normDet_section (m + k) k N A (LinearMap.ker Γ) S E hK
    hEK hSE
  have hblock := flat_normDet_block m k Γ S T hΓ hfst hsnd
  have hadj : (Γ.domRestrict (LinearMap.ker Γ)ᗮ).normDet = (LinearMap.adjoint Γ).normDet := by
    have hm : ∀ y, LinearMap.adjoint Γ y ∈ (LinearMap.ker Γ)ᗮ := by
      intro y
      rw [LinearMap.orthogonal_ker]
      exact ⟨y, rfl⟩
    have ha : (LinearMap.adjoint Γ).codRestrict (LinearMap.ker Γ)ᗮ hm =
        LinearMap.adjoint (Γ.domRestrict (LinearMap.ker Γ)ᗮ) := by
      apply (LinearMap.eq_adjoint_iff _ _).mpr
      intro y x
      exact LinearMap.adjoint_inner_left Γ x y
    have hd : finrank ℝ (LinearMap.ker Γ)ᗮ = finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      have h := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker Γ)
      rw [hK, finrank_euclideanSpace_fin] at h
      rw [finrank_euclideanSpace_fin]
      omega
    classical
    let b₁ := stdOrthonormalBasis ℝ (LinearMap.ker Γ)ᗮ
    let b₂ := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin m))).reindex (finCongr hd.symm)
    rw [← LinearMap.normDet_codRestrict hm, ha,
      (LinearMap.adjoint _).normDet_eq_norm_det_toMatrix b₂ b₁,
      (Γ.domRestrict _).normDet_eq_norm_det_toMatrix b₁ b₂, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose]
    simp
  rw [hblock, ← hsec, hadj]
  ring
private theorem critical_part : ∀ (m k N : ℕ) (D : Set (EuclideanSpace ℝ (Fin (m + k))))
    (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)) (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)), IsOpen D → ContDiffOn ℝ 1 ψ D →
    (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      μHE[k] ({u | ¬ Function.Surjective (fderiv ℝ G u)} ∩ G ⁻¹' {y}) = 0) →
    ∀ B ⊆ D, MeasurableSet B → B ⊆ {u | ¬ Function.Surjective (fderiv ℝ G u)} →
    ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ →
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) volume ∧
    ∫⁻ u in B, φ (ψ u) * ENNReal.ofReal (((fderiv ℝ ψ u).toLinearMap ∘ₗ
      (LinearMap.ker (fderiv ℝ G u).toLinearMap).subtype).normDet *
      (LinearMap.adjoint (fderiv ℝ G u).toLinearMap).normDet) =
    ∫⁻ y, (∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume := by
  intro m k N D ψ G hD hψ hcrit B hBD hB hBcrit φ hφ
  have hdet : ∀ u ∈ B, (LinearMap.adjoint (fderiv ℝ G u).toLinearMap).normDet = 0 := by
    intro u hu
    rw [LinearMap.normDet_eq_zero_iff_ker_ne_bot, ← LinearMap.orthogonal_range, Ne,
      Submodule.orthogonal_eq_bot_iff, LinearMap.range_eq_top]
    exact hBcrit hu
  have hlhs : ∫⁻ u in B, φ (ψ u) * ENNReal.ofReal (((fderiv ℝ ψ u).toLinearMap ∘ₗ
      (LinearMap.ker (fderiv ℝ G u).toLinearMap).subtype).normDet *
      (LinearMap.adjoint (fderiv ℝ G u).toLinearMap).normDet) = 0 := by
    refine (setLIntegral_congr_fun hB fun u hu ↦ ?_).trans lintegral_zero
    simp only [hdet u hu, mul_zero, ENNReal.ofReal_zero]
  have hnull : ∀ S ⊆ D, μHE[k] S = 0 → μHE[k] (ψ '' S) = 0 := by
    intro S hSD hS
    have hloc : ∀ x ∈ S, ∃ o : Set (EuclideanSpace ℝ (Fin (m + k))), IsOpen o ∧ x ∈ o ∧
        ∃ K : ℝ≥0, LipschitzOnWith K ψ o := by
      intro x hx
      obtain ⟨K, t, ht, hK⟩ := (hψ.contDiffAt (hD.mem_nhds (hSD hx))).exists_lipschitzOnWith
      obtain ⟨o, hot, ho, hxo⟩ := mem_nhds_iff.mp ht
      exact ⟨o, ho, hxo, K, hK.mono hot⟩
    choose! o ho hxo K hK using hloc
    obtain ⟨T, hTS, hTc, hTo⟩ := TopologicalSpace.isOpen_biUnion_countable S o ho
    have hcover : ψ '' S ⊆ ⋃ x ∈ T, ψ '' (S ∩ o x) := by
      rintro _ ⟨z, hz, rfl⟩
      have hzT : z ∈ ⋃ x ∈ T, o x := by
        rw [hTo]
        exact mem_biUnion hz (hxo z hz)
      obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.mp hzT
      exact mem_iUnion₂.mpr ⟨x, hxT, z, ⟨hz, hzx⟩, rfl⟩
    have hpiece : ∀ x ∈ T, μHE[k] (ψ '' (S ∩ o x)) = 0 := by
      intro x hx
      have hL : LipschitzOnWith (K x) ψ (S ∩ o x) := (hK x (hTS hx)).mono inter_subset_right
      have h := LipschitzOnWith.euclideanHausdorffMeasure_image_le k hL
      rw [measure_mono_null inter_subset_left hS, mul_zero] at h
      exact nonpos_iff_eq_zero.mp h
    exact measure_mono_null hcover ((measure_biUnion_null_iff hTc).2 hpiece)
  have hae : (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) =ᵐ[volume]
      fun _ ↦ 0 := by
    filter_upwards [hcrit] with y hy
    exact setLIntegral_measure_zero _ _ (hnull _ (inter_subset_left.trans hBD)
      (measure_mono_null (inter_subset_inter_left _ hBcrit) hy))
  exact ⟨aemeasurable_const.congr hae.symm, by rw [hlhs, lintegral_congr_ae hae, lintegral_zero]⟩
private theorem exists_implicit_chart_fst_eq : ∀ (m k : ℕ) (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)) (D : Set (EuclideanSpace ℝ (Fin (m + k)))) (u₀ : EuclideanSpace ℝ (Fin (m + k))), IsOpen D → u₀ ∈ D → ContDiff ℝ 1 G → Function.Surjective (fderiv ℝ G u₀) → ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + k))) (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))), u₀ ∈ Φ.source ∧ Φ.source ⊆ D ∧ ContDiffOn ℝ 1 Φ Φ.source ∧ ContDiffOn ℝ 1 Φ.symm Φ.target ∧ ∀ u ∈ Φ.source, (Φ u).fst = G u := by
  intro m k G D u₀ hD hu₀ hG hsurj
  set K₀ : Submodule ℝ (EuclideanSpace ℝ (Fin (m + k))) := (fderiv ℝ G u₀).ker
  have hdim : finrank ℝ K₀ = k := by
    have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ G u₀).toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h
    change m + finrank ℝ K₀ = m + k at h
    omega
  let ι : K₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := ((stdOrthonormalBasis ℝ K₀).reindex (finCongr hdim)).repr
  let π : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (ι.toContinuousLinearEquiv : K₀ →L[ℝ] EuclideanSpace ℝ (Fin k)).comp K₀.orthogonalProjectionOnto
  have hπ : ∀ v : K₀, π v = ι v := fun v ↦ by
    simp [π, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  let σ := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm
  let F : EuclideanSpace ℝ (Fin (m + k)) → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) := fun u ↦ σ (G u, π u)
  have hF : ContDiff ℝ 1 F := σ.contDiff.comp (hG.prodMk π.contDiff)
  let L : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (σ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).comp ((fderiv ℝ G u₀).prod π)
  have hFL : HasFDerivAt F L u₀ :=
    σ.hasFDerivAt.comp u₀ (((hG.differentiable one_ne_zero) u₀).hasFDerivAt.prodMk π.hasFDerivAt)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : (fderiv ℝ G u₀ v, π v) = 0 := by
      simpa [L] using hv
    have hvK : v ∈ K₀ := LinearMap.mem_ker.mpr (congrArg Prod.fst h0)
    have hιv : ι ⟨v, hvK⟩ = 0 := by
      rw [← hπ]
      exact congrArg Prod.snd h0
    exact congrArg Subtype.val (ι.map_eq_zero_iff.mp hιv)
  have hsurjL : Function.Surjective L := by
    intro z
    obtain ⟨v₁, hv₁⟩ := hsurj z.fst
    let c : K₀ := ι.symm (z.snd - π v₁)
    refine ⟨v₁ + c, ?_⟩
    have h1 : fderiv ℝ G u₀ (c : EuclideanSpace ℝ (Fin (m + k))) = 0 := LinearMap.mem_ker.mp c.2
    have h2 : π c = z.snd - π v₁ := by
      rw [hπ]
      exact ι.apply_symm_apply _
    have e1 : fderiv ℝ G u₀ (v₁ + c) = z.fst := by rw [map_add, h1, add_zero, hv₁]
    have e2 : π (v₁ + c) = z.snd := by rw [map_add, h2, add_sub_cancel]
    change σ (fderiv ℝ G u₀ (v₁ + c), π (v₁ + c)) = z
    rw [e1, e2]
    rfl
  let f' : EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurjL)
  have hf' : (f' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) = L :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hstrict : HasStrictFDerivAt F (f' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) u₀ :=
    hF.contDiffAt.hasStrictFDerivAt' (hf' ▸ hFL) one_ne_zero
  let W : Set (EuclideanSpace ℝ (Fin (m + k))) := fderiv ℝ F ⁻¹' Set.range ContinuousLinearEquiv.toContinuousLinearMap
  have hW : IsOpen W := ContinuousLinearEquiv.isOpen.preimage (hF.continuous_fderiv one_ne_zero)
  have hu₀W : u₀ ∈ W := ⟨f', by rw [hFL.fderiv, ← hf']⟩
  have hU : IsOpen (D ∩ W) := hD.inter hW
  let Φ := (hstrict.toOpenPartialHomeomorph F).restrOpen (D ∩ W) hU
  have hΦ : (Φ : EuclideanSpace ℝ (Fin (m + k)) → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) = F := by
    simp only [Φ, OpenPartialHomeomorph.coe_restrOpen,
      HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  refine ⟨Φ, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hu₀, hu₀W⟩, fun u hu ↦ hu.2.1, ?_, ?_,
    ?_⟩
  · rw [hΦ]
    exact hF.contDiffOn
  · intro w hw
    have hsrc : Φ.symm w ∈ Φ.source := Φ.map_target hw
    obtain ⟨e, he⟩ := hsrc.2.2
    refine (Φ.contDiffAt_symm (f₀' := e) hw ?_ ?_).contDiffWithinAt
    · rw [hΦ]
      change HasFDerivAt F (e.toContinuousLinearMap) (Φ.symm w)
      rw [he]
      exact ((hF.differentiable one_ne_zero) _).hasFDerivAt
    · rw [hΦ]
      exact hF.contDiffAt
  · intro u hu
    rw [hΦ]
    rfl
private theorem formula_on_chart : ∀ (m k N : ℕ) (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)) (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + k))) (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))),
    ContDiffOn ℝ 1 ψ Φ.source → InjOn ψ Φ.source → ContDiffOn ℝ 1 Φ Φ.source →
    ContDiffOn ℝ 1 Φ.symm Φ.target → (∀ u ∈ Φ.source, (Φ u).fst = G u) →
    ∀ B ⊆ Φ.source, MeasurableSet B → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ →
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) volume ∧
      ∫⁻ u in B, φ (ψ u) * ENNReal.ofReal (((fderiv ℝ ψ u).toLinearMap ∘ₗ
          (LinearMap.ker (fderiv ℝ G u).toLinearMap).subtype).normDet *
          (LinearMap.adjoint (fderiv ℝ G u).toLinearMap).normDet) =
        ∫⁻ y, (∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume := by
  intro m k N ψ G Φ hψ hinj hΦ hΦs hfst B hB hBm φ hφ
  have hslice := chart_slice_lintegral m k N ψ G Φ hψ hinj hΦs hfst B hB hBm φ
    (fun V χ hV hχ hχi S hSV hS ↦
      lintegral_image_eq_lintegral_mul_normDet k N V χ hV hχ hχi S hSV hS φ)
  obtain ⟨hmeas, htonelli⟩ :=
    chart_integrand_tonelli m k N ψ Φ hψ.continuousOn B hB hBm φ hφ
  refine ⟨hmeas.aemeasurable.congr (Eventually.of_forall fun y ↦ (hslice y).symm), ?_⟩
  have hΦB : MeasurableSet (Φ '' B) :=
    hBm.image_of_continuousOn_injOn (Φ.continuousOn.mono hB) (Φ.injOn.mono hB)
  have hder : ∀ u ∈ B, HasFDerivWithinAt Φ (fderiv ℝ Φ u) B u := fun u hu ↦
    ((hΦ.differentiableOn one_ne_zero u (hB hu)).differentiableAt
      (Φ.open_source.mem_nhds (hB hu))).hasFDerivAt.hasFDerivWithinAt
  have hjac := chart_pointwise_jacobian m k N ψ G Φ hψ hΦ hΦs hfst
    (flat_jacobian_identity m k N)
  have hcov (g : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) → ℝ≥0∞) :
      ∫⁻ a in Φ '' B, g a =
        ∫⁻ u in B, ENNReal.ofReal ((fderiv ℝ Φ u).toLinearMap.normDet) * g (Φ u) := by
    have hfin : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) = m + k := by
      rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).finrank_eq,
        Module.finrank_prod]
      simp
    let e : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (m + k)) :=
      ((stdOrthonormalBasis ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))).reindex
        (finCongr hfin)).repr
    let E : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + k)) := e.toContinuousLinearEquiv
    have hes : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
    have h1 : ∫⁻ v in e '' (Φ '' B), g (e.symm v) = ∫⁻ w in Φ '' B, g w := by
      rw [hes.setLIntegral_comp_emb e.symm.toHomeomorph.measurableEmbedding]
      congr 2
      rw [Set.image_image]
      simp
    have hder' : ∀ u ∈ B, HasFDerivWithinAt (fun u ↦ e (Φ u)) (E.comp (fderiv ℝ Φ u)) B u :=
      fun u hu ↦ E.hasFDerivAt.comp_hasFDerivWithinAt u (hder u hu)
    have hinj' : InjOn (fun u ↦ e (Φ u)) B :=
      fun a ha b hb hab ↦ (Φ.injOn.mono hB) ha hb (e.injective hab)
    have h2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBm hder' hinj'
      (fun v ↦ g (e.symm v))
    rw [← h1, Set.image_image, h2]
    refine setLIntegral_congr_fun hBm (fun u hu ↦ ?_)
    simp only [LinearIsometryEquiv.symm_apply_apply]
    congr 2
    have hE : (E : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (m + k))).normDet = 1 :=
      LinearIsometry.normDet_eq_one e.toLinearIsometry
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, ← LinearMap.normDet_eq_abs_det,
      LinearMap.normDet_comp_of_finrank_eq _ _ (by rw [hfin, finrank_euclideanSpace_fin]), hE, one_mul]
  rw [lintegral_congr hslice, ← htonelli, lintegral_indicator hΦB, hcov]
  refine setLIntegral_congr_fun hBm (fun u hu ↦ ?_)
  rw [← hjac u (hB hu), ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), Φ.left_inv (hB hu)]
  ring
private theorem gluing : ∀ (n N m k : ℕ) (D Z : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), IsOpen D → ContinuousOn ψ D → InjOn ψ D → Continuous G → (∀ B ⊆ D, MeasurableSet B → B ⊆ Z → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ → AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) volume ∧ ∫⁻ u in B, φ (ψ u) * w u = ∫⁻ y, (∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume) → (∀ p ∈ D, p ∉ Z → ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ p ∈ O ∧ ∀ B ⊆ D ∩ O, MeasurableSet B → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ → AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) volume ∧ ∫⁻ u in B, φ (ψ u) * w u = ∫⁻ y, (∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume) → ∀ B ⊆ D, MeasurableSet B → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ → AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) volume ∧ ∫⁻ u in B, φ (ψ u) * w u = ∫⁻ y, (∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume := by
  intro n N m k D Z ψ G w _hD hψc hψi hG hCrit hLoc B hBD hBm φ hφ
  classical
  have hLoc' : ∀ p : ↥(D \ Z), ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ (p : EuclideanSpace ℝ (Fin n)) ∈ O ∧
      ∀ B ⊆ D ∩ O, MeasurableSet B → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ →
        AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) volume ∧
          ∫⁻ u in B, φ (ψ u) * w u =
            ∫⁻ y, (∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume :=
    fun p ↦ hLoc p p.2.1 p.2.2
  choose O hOo hpO hOgood using hLoc'
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hOo
  have hcovT : D \ Z ⊆ ⋃ i ∈ T, O i := by
    intro x hx
    rw [hTU]
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hpO _⟩
  by_cases hT : T.Nonempty
  swap
  · have hBZ : B ⊆ Z := by
      intro x hxB
      by_contra hxZ
      obtain ⟨i, hiT, -⟩ := mem_iUnion₂.1 (hcovT ⟨hBD hxB, hxZ⟩)
      exact hT ⟨i, hiT⟩
    exact hCrit B hBD hBm hBZ φ hφ
  obtain ⟨e, he⟩ := hTc.exists_eq_range hT
  set U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ O (e j) with hUdef
  have hUo : ∀ j, IsOpen (U j) := fun j ↦ hOo _
  have hcover : D \ Z ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨i, hiT, hxi⟩ := mem_iUnion₂.1 (hcovT hx)
    rw [he] at hiT
    obtain ⟨j, rfl⟩ := hiT
    exact mem_iUnion.2 ⟨j, hxi⟩
  let C : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun t ↦ Nat.casesOn t (B \ ⋃ j, U j) (fun j ↦ B ∩ U j)
  have hCm : ∀ t, MeasurableSet (C t) := by
    intro t
    cases t with
    | zero => exact hBm.diff (MeasurableSet.iUnion fun j ↦ (hUo j).measurableSet)
    | succ j => exact hBm.inter (hUo j).measurableSet
  have hCB : ∀ t, C t ⊆ B := by
    intro t
    cases t with
    | zero => exact sdiff_subset
    | succ j => exact inter_subset_left
  have hCU : ⋃ t, C t = B := by
    refine Subset.antisymm (iUnion_subset hCB) fun x hxB ↦ ?_
    by_cases hx : x ∈ ⋃ j, U j
    · obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨j + 1, ⟨hxB, hxj⟩⟩
    · exact mem_iUnion.2 ⟨0, ⟨hxB, hx⟩⟩
  set P : ℕ → Set (EuclideanSpace ℝ (Fin n)) := disjointed C with hPdef
  have hPm : ∀ t, MeasurableSet (P t) := MeasurableSet.disjointed hCm
  have hPd : Pairwise (Function.onFun Disjoint P) := disjoint_disjointed C
  have hPU : ⋃ t, P t = B := by rw [hPdef, iUnion_disjointed, hCU]
  have hPC : ∀ t, P t ⊆ C t := disjointed_subset C
  have hPD : ∀ t, P t ⊆ D := fun t ↦ (hPC t).trans ((hCB t).trans hBD)
  have hPgood : ∀ t, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ →
      AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (P t ∩ G ⁻¹' {y}), φ x ∂μHE[k]) volume ∧
        ∫⁻ u in P t, φ (ψ u) * w u =
          ∫⁻ y, (∫⁻ x in ψ '' (P t ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume := by
    intro t
    cases t with
    | zero =>
      refine hCrit (P 0) (hPD 0) (hPm 0) fun x hx ↦ ?_
      have hx' : x ∈ B \ ⋃ j, U j := hPC 0 hx
      by_contra hxZ
      exact hx'.2 (hcover ⟨hBD hx'.1, hxZ⟩)
    | succ j =>
      refine hOgood (e j) (P (j + 1)) (fun x hx ↦ ⟨hPD _ hx, ?_⟩) (hPm _)
      have hx' : x ∈ B ∩ U j := hPC (j + 1) hx
      exact hx'.2
  have hslice : ∀ y : EuclideanSpace ℝ (Fin m),
      ψ '' (B ∩ G ⁻¹' {y}) = ⋃ t, ψ '' (P t ∩ G ⁻¹' {y}) := by
    intro y
    rw [← image_iUnion, ← iUnion_inter, hPU]
  have hslice_meas : ∀ (y : EuclideanSpace ℝ (Fin m)) t, MeasurableSet (ψ '' (P t ∩ G ⁻¹' {y})) := by
    intro y t
    have hsub : P t ∩ G ⁻¹' {y} ⊆ D := inter_subset_left.trans (hPD t)
    exact ((hPm t).inter (isClosed_singleton.preimage hG).measurableSet).image_of_continuousOn_injOn
      (hψc.mono hsub) (hψi.mono hsub)
  have hslice_disj : ∀ y : EuclideanSpace ℝ (Fin m),
      Pairwise (Function.onFun Disjoint fun t ↦ ψ '' (P t ∩ G ⁻¹' {y})) := by
    intro y a b hab
    exact Disjoint.image ((hPd hab).mono inter_subset_left inter_subset_left) hψi
      (inter_subset_left.trans (hPD a)) (inter_subset_left.trans (hPD b))
  have hfun : (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) =
      fun y ↦ ∑' t, ∫⁻ x in ψ '' (P t ∩ G ⁻¹' {y}), φ x ∂μHE[k] := by
    funext y
    rw [hslice y, lintegral_iUnion (hslice_meas y) (hslice_disj y)]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact AEMeasurable.tsum fun t ↦ (hPgood t φ hφ).1
  · calc ∫⁻ u in B, φ (ψ u) * w u = ∫⁻ u in ⋃ t, P t, φ (ψ u) * w u := by rw [hPU]
      _ = ∑' t, ∫⁻ u in P t, φ (ψ u) * w u := lintegral_iUnion hPm hPd _
      _ = ∑' t, ∫⁻ y, (∫⁻ x in ψ '' (P t ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume := by
        congr 1
        funext t
        exact (hPgood t φ hφ).2
      _ = ∫⁻ y, ∑' t, (∫⁻ x in ψ '' (P t ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume :=
        (lintegral_tsum fun t ↦ (hPgood t φ hφ).1).symm
      _ = ∫⁻ y, (∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume := by rw [hfun]
private theorem isLocalParametrization_id_univ (n : ℕ) :
    Submanifold.IsLocalParametrization 1 (univ : Set (EuclideanSpace ℝ (Fin n))) univ univ id :=
  ⟨isOpen_univ, isOpen_univ, contDiffOn_id, injOn_id _, by rw [image_id, univ_inter],
    fun K hK _ ↦ by rwa [preimage_id, univ_inter], fun x _ ↦ by
      rw [fderiv_id, ContinuousLinearMap.coe_id']
      exact Function.injective_id⟩
theorem ae_slice_measure_zero_of_fderiv_not_surjective : ∀ (m k : ℕ) (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)), 0 < k →
    ContDiff ℝ 1 G → ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      μHE[k] ({u | ¬ Function.Surjective (fderiv ℝ G u)} ∩ G ⁻¹' {y}) = 0 := by
  intro m k G hk hG
  have hpar := isLocalParametrization_id_univ (m + k)
  have hM : Submanifold.IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1
      (univ : Set (EuclideanSpace ℝ (Fin (m + k)))) :=
    ⟨le_rfl, fun y _ ↦ ⟨univ, univ, id, mem_univ y, hpar⟩⟩
  filter_upwards [critical_fibers_null hM hk isOpen_univ (subset_univ _) hG.contDiffOn] with y hy
  refine measure_mono_null ?_ hy
  intro u hu
  refine ⟨mem_univ u, hu.2, ?_⟩
  have hT : Submanifold.tangentSpace univ u (mem_univ u) = LinearMap.range
      (fderiv ℝ (id : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin (m + k))) u).toLinearMap :=
    hpar.tangentSpace_eq_range_fderiv le_rfl (mem_univ u) (mem_univ u)
  rw [coareaJacobian_eq_zero_iff_not_surjective (mem_univ u) _ _ hT, fderiv_id,
    ContinuousLinearMap.comp_id]
  exact hu.1
theorem c1_parametric_coarea_formula : ∀ (m k N : ℕ) (D : Set (EuclideanSpace ℝ (Fin (m + k))))
    (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)) (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)), 0 < m → 0 < k → IsOpen D →
    ContDiffOn ℝ 1 ψ D → InjOn ψ D → ContDiff ℝ 1 G → ∀ B ⊆ D, MeasurableSet B →
    ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ →
      AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) volume ∧
        ∫⁻ u in B, φ (ψ u) * ENNReal.ofReal
            (((fderiv ℝ ψ u).toLinearMap ∘ₗ
                (LinearMap.ker (fderiv ℝ G u).toLinearMap).subtype).normDet *
              (LinearMap.adjoint (fderiv ℝ G u).toLinearMap).normDet) =
          ∫⁻ y, (∫⁻ x in ψ '' (B ∩ G ⁻¹' {y}), φ x ∂μHE[k]) ∂volume := by
  intro m k N D ψ G _hm hk hD hψ hinj hG
  refine gluing (m + k) N m k D {u | ¬ Function.Surjective (fderiv ℝ G u)} ψ G
    (fun u ↦ ENNReal.ofReal
      (((fderiv ℝ ψ u).toLinearMap ∘ₗ (LinearMap.ker (fderiv ℝ G u).toLinearMap).subtype).normDet *
        (LinearMap.adjoint (fderiv ℝ G u).toLinearMap).normDet))
    hD hψ.continuousOn hinj hG.continuous ?_ ?_
  · exact critical_part m k N D ψ G hD hψ
      (ae_slice_measure_zero_of_fderiv_not_surjective m k G hk hG)
  · intro p hpD hpZ
    obtain ⟨Φ, hpΦ, hsrc, hΦ, hΦs, hfst⟩ :=
      exists_implicit_chart_fst_eq m k G D p hD hpD hG (not_not.mp hpZ)
    refine ⟨Φ.source, Φ.open_source, hpΦ, fun B hB hBm φ hφ ↦ ?_⟩
    exact formula_on_chart m k N ψ G Φ (hψ.mono hsrc) (hinj.mono hsrc) hΦ hΦs
      hfst B (hB.trans inter_subset_right) hBm φ hφ
end DifferentialGeometry.Analysis.GeometricMeasure.Coarea
