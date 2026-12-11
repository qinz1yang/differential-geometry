/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic

@[expose] public section

open Filter Function Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

def affinePullbackForm (L : E →L[ℝ] F) (b : F) {n : ℕ}
    (omega : EuclideanForm F n) : EuclideanForm E n :=
  fun x => (omega (b + L x)).compContinuousLinearMap L

theorem affinePullbackForm_isSmoothForm (L : E →L[ℝ] F) (b : F) {n : ℕ}
    {omega : EuclideanForm F n} (homega : IsSmoothForm omega) :
    IsSmoothForm (affinePullbackForm L b omega) := by
  have hf : ContDiff ℝ ∞ (fun x : E => b + L x) := contDiff_const.add L.contDiff
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin n) (F := ℝ) L).contDiff.comp
    (homega.comp hf)

theorem tsupport_affinePullbackForm_subset (L : E →L[ℝ] F) (b : F) {n : ℕ}
    (omega : EuclideanForm F n) :
    tsupport (affinePullbackForm L b omega) ⊆ (fun x => b + L x) ⁻¹' tsupport omega :=
  (tsupport_comp_subset
    (g := ContinuousAlternatingMap.compContinuousLinearMapCLM L) (map_zero _) _).trans
      (tsupport_comp_subset_preimage omega (continuous_const.add L.continuous))

theorem affinePullbackForm_isTestForm (L : E →L[ℝ] F) (b : F)
    (hproper : IsProperMap (fun x => b + L x)) {n : ℕ}
    {omega : EuclideanForm F n} (homega : IsTestForm omega) :
    IsTestForm (affinePullbackForm L b omega) :=
  ⟨affinePullbackForm_isSmoothForm L b homega.1,
    (hproper.isCompact_preimage homega.2).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_affinePullbackForm_subset L b omega)⟩

def affinePullbackTestOn (L : E →L[ℝ] F) (b : F)
    (hproper : IsProperMap (fun x => b + L x)) (V : Set F) (n : ℕ) :
    TestFormOn V n →ₗ[ℝ] TestFormOn ((fun x => b + L x) ⁻¹' V) n where
  toFun omega := by
    refine ⟨affinePullbackForm L b (omega : EuclideanForm F n), ?_⟩
    change IsTestForm (affinePullbackForm L b (omega : EuclideanForm F n)) ∧
      tsupport (affinePullbackForm L b (omega : EuclideanForm F n)) ⊆ (fun x => b + L x) ⁻¹' V
    exact ⟨affinePullbackForm_isTestForm L b hproper omega.property.1,
      (tsupport_affinePullbackForm_subset L b (omega : EuclideanForm F n)).trans
        (preimage_mono omega.property.2)⟩
  map_add' omega eta := by
    apply Subtype.ext
    funext x
    ext v
    simp [affinePullbackForm]
  map_smul' c omega := by
    apply Subtype.ext
    funext x
    ext v
    simp [affinePullbackForm]

@[simp] theorem affinePullbackTestOn_coe (L : E →L[ℝ] F) (b : F)
    (hproper : IsProperMap (fun x => b + L x)) (V : Set F) (n : ℕ)
    (omega : TestFormOn V n) :
    (affinePullbackTestOn L b hproper V n omega : EuclideanForm E n) =
      affinePullbackForm L b omega := rfl

private def affinePullbackJet (L : E →L[ℝ] F) (n k : ℕ) :
    (F [×k]→L[ℝ] Covector F n) →L[ℝ] (E [×k]→L[ℝ] Covector E n) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E)
    (Covector F n) (Covector E n) (ContinuousAlternatingMap.compContinuousLinearMapCLM L)).comp
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L))

private theorem affinePullbackJet_uniformContinuous (L : E →L[ℝ] F) (n k : ℕ) :
    UniformContinuous (affinePullbackJet L n k) := by
  let A : (F [×k]→L[ℝ] Covector F n) →+ (E [×k]→L[ℝ] Covector E n) :=
    { toFun := affinePullbackJet L n k
      map_zero' := map_zero _
      map_add' := map_add _ }
  exact uniformContinuous_of_continuousAt_zero A
    (affinePullbackJet L n k).continuous.continuousAt

private theorem iteratedFDeriv_affinePullbackForm (L : E →L[ℝ] F) (b : F) {n : ℕ}
    {omega : EuclideanForm F n} (homega : IsSmoothForm omega) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (affinePullbackForm L b omega) x =
      affinePullbackJet L n k (iteratedFDeriv ℝ k omega (b + L x)) := by
  change iteratedFDeriv ℝ k
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM L) ∘
      ((fun y => omega (b + y)) ∘ L)) x = _
  have hshift : ContDiff ℝ ∞ (fun y : F => omega (b + y)) :=
    homega.comp (show ContDiff ℝ ∞ (fun y : F => b + y) from contDiff_const.add contDiff_id)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousAlternatingMap.compContinuousLinearMapCLM L)
    (hshift.comp L.contDiff).contDiffAt (by simp)]
  rw [L.iteratedFDeriv_comp_right hshift x (by simp),
    iteratedFDeriv_comp_add_left]
  rfl

theorem TestFormOnConverges.affinePullback (L : E →L[ℝ] F) (b : F)
    (hproper : IsProperMap (fun x => b + L x)) {V : Set F} {n : ℕ}
    {omegaSeq : ℕ → TestFormOn V n} {omega : TestFormOn V n}
    (h : TestFormOnConverges omegaSeq omega) :
    TestFormOnConverges
      (fun j => affinePullbackTestOn L b hproper V n (omegaSeq j))
      (affinePullbackTestOn L b hproper V n omega) := by
  rcases h with ⟨K, hK, hKV, hseq, homega, hderiv⟩
  refine ⟨(fun x => b + L x) ⁻¹' K, hproper.isCompact_preimage hK, preimage_mono hKV,
    fun j => (tsupport_affinePullbackForm_subset L b _).trans (preimage_mono (hseq j)),
    (tsupport_affinePullbackForm_subset L b _).trans (preimage_mono homega), ?_⟩
  intro k
  have hcomp := (affinePullbackJet_uniformContinuous L n k).comp_tendstoUniformlyOn
    ((hderiv k).comp (fun x => b + L x))
  simpa only [Function.comp_def, affinePullbackTestOn_coe,
    ← iteratedFDeriv_affinePullbackForm L b omega.property.1.1 k,
    ← iteratedFDeriv_affinePullbackForm L b (omegaSeq _ |>.property.1.1) k] using hcomp

theorem extDeriv_affinePullbackForm (L : E →L[ℝ] F) (b : F) {n : ℕ}
    {omega : EuclideanForm F n} (homega : IsSmoothForm omega) :
    extDeriv (affinePullbackForm L b omega) =
      affinePullbackForm L b (extDeriv omega) := by
  have hdf (x : E) : fderiv ℝ (fun y => b + L y) x = L := by
    simp only [fderiv_const_add, L.fderiv]
  funext x
  change extDeriv (fun y => (omega (b + L y)).compContinuousLinearMap L) x = _
  simpa only [hdf, affinePullbackForm] using
    (extDeriv_pullback (r := ∞) (homega.differentiable (by simp)).differentiableAt
      (show ContDiff ℝ ∞ (fun y => b + L y) from contDiff_const.add L.contDiff).contDiffAt
      (by simp) (x := x))

theorem affinePullbackTestOn_extDeriv (L : E →L[ℝ] F) (b : F)
    (hproper : IsProperMap (fun x => b + L x)) (V : Set F) (n : ℕ)
    (omega : TestFormOn V n) :
    affinePullbackTestOn L b hproper V (n + 1) (extDerivTestOn V n omega) =
      extDerivTestOn ((fun x => b + L x) ⁻¹' V) n
        (affinePullbackTestOn L b hproper V n omega) := by
  apply Subtype.ext
  exact (extDeriv_affinePullbackForm L b omega.property.1.1).symm

def CurrentOn.affinePushforward (L : E →L[ℝ] F) (b : F)
    (hproper : IsProperMap (fun x => b + L x)) {V : Set F} {n : ℕ}
    (T : CurrentOn ((fun x => b + L x) ⁻¹' V) n) :
    CurrentOn V n where
  toAlgebraicCurrent := T.toAlgebraicCurrent.comp (affinePullbackTestOn L b hproper V n)
  continuous' omegaSeq h := by
    apply T.continuous'
    simpa only [map_zero] using h.affinePullback L b hproper

@[simp] theorem CurrentOn.affinePushforward_apply (L : E →L[ℝ] F) (b : F)
    (hproper : IsProperMap (fun x => b + L x)) {V : Set F} {n : ℕ}
    (T : CurrentOn ((fun x => b + L x) ⁻¹' V) n)
    (omega : TestFormOn V n) :
    T.affinePushforward L b hproper omega = T (affinePullbackTestOn L b hproper V n omega) := rfl

theorem CurrentOn.boundary_affinePushforward (L : E →L[ℝ] F) (b : F)
    (hproper : IsProperMap (fun x => b + L x)) {V : Set F} {n : ℕ}
    (T : CurrentOn ((fun x => b + L x) ⁻¹' V) (n + 1)) :
    (T.affinePushforward L b hproper).boundary = T.boundary.affinePushforward L b hproper := by
  apply CurrentOn.ext
  intro omega
  simp only [CurrentOn.boundary_apply, CurrentOn.affinePushforward_apply,
    affinePullbackTestOn_extDeriv]

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
