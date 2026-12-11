/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

open Filter MeasureTheory Set Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Varifold

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}

def isLocallyLp (V : Varifold n U) (H : E → E) (p : ℝ) : Prop :=
  0 < p ∧ ∀ K : Set E, IsCompact K → K ⊆ U → MemLp H (ENNReal.ofReal p) (V.weight.restrict K)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem withDensity_restrict_eq_of_equiv {μ : Measure E} {M M' : Set E} {θ θ' : E → ℝ}
    (h1 : μ ((M \ M') ∪ (M' \ M)) = 0) (h2 : ∀ᵐ x ∂μ.restrict (M ∩ M'), θ' x = θ x) :
    (μ.restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x)) =
      (μ.restrict M').withDensity (fun x ↦ ENNReal.ofReal (θ' x)) := by
  rw [measure_union_null_iff] at h1
  have hab : M =ᵐ[μ] M' := ae_eq_set.2 h1
  have hsub : M' \ (M ∩ M') ⊆ M' \ M := fun x hx ↦ ⟨hx.1, fun ha ↦ hx.2 ⟨ha, hx.1⟩⟩
  have hib : (M ∩ M' : Set E) =ᵐ[μ] M' := by
    refine ae_eq_set.2 ⟨?_, measure_mono_null hsub h1.2⟩
    rw [Set.sdiff_eq_empty.mpr Set.inter_subset_right]
    exact measure_empty
  rw [Measure.restrict_congr_set hib] at h2
  rw [Measure.restrict_congr_set hab]
  exact withDensity_congr_ae (h2.mono fun x hx ↦ by simp only [hx])

omit [FiniteDimensional ℝ E] in
open scoped Pointwise in
private theorem euclideanHausdorffMeasure_blowUp_image_eq_zero (x : E) {r : ℝ} (hr : r ≠ 0)
    {N : Set E} (hN : (μHE[n] : Measure E) N = 0) :
    (μHE[n] : Measure E) (blowUp x r '' N) = 0 := by
  have himg : blowUp x r '' N = r⁻¹ • ((fun y ↦ y + -x) '' N) := by
    rw [← Set.image_smul, Set.image_image]
    congr 1
    funext y
    simp only [blowUp, sub_eq_add_neg]
  rw [himg, Measure.euclideanHausdorffMeasure_smul₀ n (inv_ne_zero hr),
    (isometry_add_right (-x)).euclideanHausdorffMeasure_image, hN, smul_zero]

omit [FiniteDimensional ℝ E] in
private theorem hasApproximateTangentSpaceAt_congr {M M' : Set E}
    (h : M =ᵐ[(μHE[n] : Measure E)] M') (x : E) (P : Submodule ℝ E) :
    HasApproximateTangentSpaceAt n M x P ↔ HasApproximateTangentSpaceAt n M' x P := by
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hae : (blowUp x r '' M : Set E) =ᵐ[(μHE[n] : Measure E)] blowUp x r '' M' :=
    ae_eq_set.2 ⟨measure_mono_null (subset_image_sdiff _ _ _)
        (euclideanHausdorffMeasure_blowUp_image_eq_zero x hr0 h1),
      measure_mono_null (subset_image_sdiff _ _ _)
        (euclideanHausdorffMeasure_blowUp_image_eq_zero x hr0 h2)⟩
  rw [Measure.restrict_congr_set hae]

theorem RectifiableVarifold.ofTangentField_congr_ae {M M' : Set E} {θ θ' : E → ℝ}
    {P P' : E → Grassmannian n E}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M), HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hM' : CountablyRectifiable n M') (hθ' : IsLocallyIntegrableMultiplicity n M' θ')
    (hPm' : AEMeasurable P' ((μHE[n].restrict M').withDensity (fun x ↦ ENNReal.ofReal (θ' x))))
    (hPt' : ∀ᵐ x ∂(μHE[n].restrict M'), HasApproximateTangentSpaceAt n M' x (P' x).toSubmodule)
    (hMM' : (μHE[n] : Measure E) ((M \ M') ∪ (M' \ M)) = 0)
    (hθθ' : ∀ᵐ x ∂(μHE[n] : Measure E).restrict (M ∩ M'), θ' x = θ x) :
    RectifiableVarifold.ofTangentField hM hθ hPm hPt =
      RectifiableVarifold.ofTangentField hM' hθ' hPm' hPt' := by
  have hw := withDensity_restrict_eq_of_equiv hMM' hθθ'
  have hae : M =ᵐ[(μHE[n] : Measure E)] M' := ae_eq_set.2 (measure_union_null_iff.1 hMM')
  have hPt₂ : ∀ᵐ x ∂((μHE[n] : Measure E).restrict M),
      HasApproximateTangentSpaceAt n M x (P' x).toSubmodule := by
    rw [Measure.restrict_congr_set hae]
    filter_upwards [hPt'] with x hx
    exact (hasApproximateTangentSpaceAt_congr hae x _).2 hx
  have hPP : P =ᵐ[(μHE[n] : Measure E).restrict M] P' := by
    filter_upwards [hPt, hPt₂] with x h1 h2
    exact Grassmannian.ext (h1.unique h2)
  have hPPw : P =ᵐ[((μHE[n] : Measure E).restrict M).withDensity
      (fun x ↦ ENNReal.ofReal (θ x))] P' :=
    (withDensity_absolutelyContinuous _ _).ae_le hPP
  apply RectifiableVarifold.ext
  change (((μHE[n] : Measure E).restrict M).withDensity
      (fun x ↦ ENNReal.ofReal (θ x))).map (fun x ↦ (x, P x)) =
    (((μHE[n] : Measure E).restrict M').withDensity
      (fun x ↦ ENNReal.ofReal (θ' x))).map (fun x ↦ (x, P' x))
  rw [← hw]
  exact Measure.map_congr (hPPw.mono fun x hx ↦ congrArg (Prod.mk x) hx)

end DifferentialGeometry.Analysis.GeometricMeasure.Varifold
