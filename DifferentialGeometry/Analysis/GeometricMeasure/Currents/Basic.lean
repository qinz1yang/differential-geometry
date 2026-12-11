/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Forms
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FormsDuality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Defs

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal MeasureTheory Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem extDeriv_isTestForm {n : ℕ} {omega : EuclideanForm E n}
    (homega : IsTestForm omega) : IsTestForm (extDeriv omega) := by
  change IsSmoothForm omega ∧ HasCompactSupport omega at homega
  change IsSmoothForm (extDeriv omega) ∧
    HasCompactSupport (extDeriv omega)
  constructor
  · change ContDiff ℝ ∞
      (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ omega x))
    simpa only [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      Function.comp_def] using
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp
        (homega.1.fderiv_right (by simp))
  · change HasCompactSupport
      (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ omega x))
    apply (homega.2.fderiv ℝ).comp_left
    exact map_zero _

theorem tsupport_extDeriv_subset {n : ℕ}
    (omega : EuclideanForm E n) :
    tsupport (extDeriv omega) ⊆ tsupport omega := by
  change tsupport
    (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ omega x)) ⊆
      tsupport omega
  exact (tsupport_comp_subset
    (g := ContinuousAlternatingMap.alternatizeUncurryFin) (map_zero _) _).trans
      (tsupport_fderiv_subset ℝ)

def extDerivTestOn (U : Set E) (n : ℕ) :
    TestFormOn (E := E) U n →ₗ[ℝ] TestFormOn (E := E) U (n + 1) where
  toFun omega := ⟨extDeriv (omega : EuclideanForm E n), by
    constructor
    · exact extDeriv_isTestForm omega.property.1
    · exact (tsupport_extDeriv_subset
        (omega : EuclideanForm E n)).trans omega.property.2⟩
  map_add' omega eta := by
    apply Subtype.ext
    funext x
    exact extDeriv_add
      ((omega.property.1.1.differentiable (by simp)).differentiableAt)
      ((eta.property.1.1.differentiable (by simp)).differentiableAt)
  map_smul' c omega := by
    apply Subtype.ext
    funext x
    exact extDeriv_smul c (omega : EuclideanForm E n)

private def derivativePostcomposeJet {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (L : (E →L[ℝ] F) →L[ℝ] G) :
    (E [×(k + 1)]→L[ℝ] F) →L[ℝ] (E [×k]→L[ℝ] G) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E)
    (E →L[ℝ] F) G L).comp
      (continuousMultilinearCurryRightEquiv' ℝ k E F).toContinuousLinearEquiv.toContinuousLinearMap

private theorem derivativePostcomposeJet_uniformContinuous {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (L : (E →L[ℝ] F) →L[ℝ] G) :
    UniformContinuous (derivativePostcomposeJet k L) :=
  (derivativePostcomposeJet k L).uniformContinuous

private def extDerivJet (n k : ℕ) :
    (E [×(k + 1)]→L[ℝ] Covector E n) →L[ℝ]
      (E [×k]→L[ℝ] Covector E (n + 1)) :=
  derivativePostcomposeJet k (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

private theorem iteratedFDeriv_extDeriv {n : ℕ}
    {omega : EuclideanForm E n} (homega : IsSmoothForm omega)
    (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (extDeriv omega) x =
      extDerivJet n k (iteratedFDeriv ℝ (k + 1) omega x) := by
  change iteratedFDeriv ℝ k
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) ∘ fderiv ℝ omega) x = _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _
    (homega.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)]
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp [extDerivJet, derivativePostcomposeJet]

theorem TestFormOnConverges.extDeriv
    {U : Set E} {n : ℕ}
    {omegaSeq : ℕ → TestFormOn (E := E) U n}
    {omega : TestFormOn (E := E) U n}
    (h : TestFormOnConverges omegaSeq omega) :
    TestFormOnConverges
      (fun j ↦ extDerivTestOn U n (omegaSeq j))
      (extDerivTestOn U n omega) := by
  rcases h with ⟨K, hK, hKU, hseq, homega, hderiv⟩
  refine ⟨K, hK, hKU, fun j ↦ ?_, ?_, fun k ↦ ?_⟩
  · exact (tsupport_extDeriv_subset
      (omegaSeq j : EuclideanForm E n)).trans (hseq j)
  · exact (tsupport_extDeriv_subset
      (omega : EuclideanForm E n)).trans homega
  · have hcomp := (derivativePostcomposeJet_uniformContinuous k
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)).comp_tendstoUniformlyOn
        (hderiv (k + 1))
    change TendstoUniformlyOn
      (fun j x ↦ extDerivJet n k
        (iteratedFDeriv ℝ (k + 1) (omegaSeq j : EuclideanForm E n) x))
      (fun x ↦ extDerivJet n k
        (iteratedFDeriv ℝ (k + 1) (omega : EuclideanForm E n) x)) atTop K at hcomp
    simpa only [Function.comp_def, extDerivTestOn,
      LinearMap.coe_mk, AddHom.coe_mk, ← iteratedFDeriv_extDeriv
      (omega.property.1.1) k,
      ← iteratedFDeriv_extDeriv (omegaSeq _ |>.property.1.1) k]
      using hcomp

def AlgebraicCurrentOn.boundary {U : Set E} {n : ℕ}
    (T : AlgebraicCurrentOn (E := E) U (n + 1)) : AlgebraicCurrentOn (E := E) U n :=
  T.comp (extDerivTestOn U n)

@[simp] theorem AlgebraicCurrentOn.boundary_apply {U : Set E} {n : ℕ}
    (T : AlgebraicCurrentOn (E := E) U (n + 1))
    (omega : TestFormOn (E := E) U n) :
    T.boundary omega = T ((extDerivTestOn U n) omega) :=
  rfl

theorem AlgebraicCurrentOn.boundary_boundary {U : Set E} {n : ℕ}
    (T : AlgebraicCurrentOn (E := E) U ((n + 1) + 1)) :
    T.boundary.boundary = 0 := by
  apply LinearMap.ext
  intro omega
  change T ((extDerivTestOn U (n + 1))
    ((extDerivTestOn U n) omega)) = (0 : ℝ)
  rw [← T.map_zero]
  apply congrArg T
  apply Subtype.ext
  exact extDeriv_extDeriv omega.property.1.1 (by simp)

@[ext] theorem CurrentOn.ext {U : Set E} {n : ℕ}
    {S T : CurrentOn (E := E) U n}
    (h : ∀ omega, S omega = T omega) : S = T := by
  cases S
  cases T
  congr 1
  exact LinearMap.ext h

@[simp] theorem CurrentOn.zero_apply {U : Set E} {n : ℕ}
    (omega : TestFormOn (E := E) U n) :
    (0 : CurrentOn (E := E) U n) omega = 0 :=
  rfl

def CurrentOn.boundary {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U (n + 1)) :
    CurrentOn (E := E) U n where
  toAlgebraicCurrent := T.toAlgebraicCurrent.boundary
  continuous' omegaSeq h := by
    apply T.continuous'
    simpa only [map_zero] using h.extDeriv

@[simp] theorem CurrentOn.boundary_apply {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U (n + 1))
    (omega : TestFormOn (E := E) U n) :
    T.boundary omega = T (extDerivTestOn U n omega) :=
  rfl

def CurrentOn.boundaryAtDegree {U : Set E} :
    (n : ℕ) → CurrentOn (E := E) U n → CurrentBoundarySpace U n
  | 0, _ => PUnit.unit
  | _ + 1, T => T.boundary

@[simp] theorem CurrentOn.boundaryAtDegree_zero {U : Set E}
    (T : CurrentOn (E := E) U 0) :
    boundaryAtDegree 0 T = PUnit.unit :=
  rfl

@[simp] theorem CurrentOn.boundaryAtDegree_succ {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U (n + 1)) :
    boundaryAtDegree (n + 1) T = T.boundary :=
  rfl

@[simp] theorem CurrentOn.boundary_boundary {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U ((n + 1) + 1)) :
    T.boundary.boundary = 0 := by
  apply CurrentOn.ext
  intro omega
  change T.toAlgebraicCurrent.boundary.boundary omega = 0
  rw [AlgebraicCurrentOn.boundary_boundary]
  rfl

theorem WeaklyConvergesOn.boundary_pointwise
    {U : Set E} {n : ℕ}
    {Tseq : ℕ → CurrentOn (E := E) U (n + 1)}
    {T : CurrentOn (E := E) U (n + 1)}
    (h : WeaklyConvergesOn Tseq T) :
    ∀ omega : TestFormOn (E := E) U n,
      Tendsto (fun j ↦ (Tseq j).toAlgebraicCurrent.boundary omega) atTop
        (nhds (T.toAlgebraicCurrent.boundary omega)) := by
  intro omega
  exact h ((extDerivTestOn U n) omega)

theorem WeaklyConvergesOn.boundary {U : Set E} {n : ℕ}
    {Tseq : ℕ → CurrentOn (E := E) U (n + 1)}
    {T : CurrentOn (E := E) U (n + 1)}
    (h : WeaklyConvergesOn Tseq T) :
    WeaklyConvergesOn (fun j ↦ (Tseq j).boundary) T.boundary :=
  h.boundary_pointwise

def extDerivTest (n : ℕ) : TestForm E n →ₗ[ℝ] TestForm E (n + 1) where
  toFun omega := ⟨extDeriv omega, extDeriv_isTestForm omega.property⟩
  map_add' omega eta := by
    apply Subtype.ext
    funext x
    exact extDeriv_add
      ((omega.property.1.differentiable (by simp)).differentiableAt)
      ((eta.property.1.differentiable (by simp)).differentiableAt)
  map_smul' c omega := by
    apply Subtype.ext
    funext x
    exact extDeriv_smul c (omega : EuclideanForm E n)

def AlgebraicCurrent.boundary {n : ℕ} (T : AlgebraicCurrent E (n + 1)) : AlgebraicCurrent E n :=
  T.comp (extDerivTest n)

@[simp] theorem AlgebraicCurrent.boundary_apply {n : ℕ} (T : AlgebraicCurrent E (n + 1))
    (omega : TestForm E n) :
    T.boundary omega = T ⟨extDeriv omega, extDeriv_isTestForm omega.property⟩ :=
  rfl

theorem AlgebraicCurrent.boundary_boundary {n : ℕ} (T : AlgebraicCurrent E ((n + 1) + 1)) :
    T.boundary.boundary = 0 := by
  apply LinearMap.ext
  intro omega
  have homega := omega.property
  change IsSmoothForm (omega : EuclideanForm E n) ∧
    HasCompactSupport (omega : EuclideanForm E n) at homega
  change T ((extDerivTest (n + 1)) ((extDerivTest n) omega)) = (0 : ℝ)
  rw [← T.map_zero]
  apply congrArg T
  apply Subtype.ext
  exact extDeriv_extDeriv homega.1 (by simp)

@[simp] theorem AlgebraicCurrent.boundary_zero (n : ℕ) :
    AlgebraicCurrent.boundary (E := E) (n := n) 0 = 0 :=
  rfl

@[simp] theorem AlgebraicCurrent.boundary_add {n : ℕ} (S T : AlgebraicCurrent E (n + 1)) :
    (S + T).boundary = S.boundary + T.boundary :=
  rfl

@[simp] theorem AlgebraicCurrent.boundary_smul {n : ℕ} (c : ℝ) (T : AlgebraicCurrent E (n + 1)) :
    (c • T).boundary = c • T.boundary :=
  rfl

@[simp] theorem AlgebraicCurrent.boundary_sub {n : ℕ} (S T : AlgebraicCurrent E (n + 1)) :
    (S - T).boundary = S.boundary - T.boundary :=
  rfl

theorem AlgebraicCurrent.WeaklyConverges.boundary {n : ℕ}
    {Tseq : ℕ → AlgebraicCurrent E (n + 1)}
    {T : AlgebraicCurrent E (n + 1)}
    (h : AlgebraicCurrent.WeaklyConverges Tseq T) :
    AlgebraicCurrent.WeaklyConverges (fun j ↦ (Tseq j).boundary) T.boundary := by
  intro omega
  exact h ((extDerivTest n) omega)

theorem AlgebraicCurrent.comassMassOn_mono {n : ℕ} (T : AlgebraicCurrent E n) {W₁ W₂ : Set E}
    (hW : W₁ ⊆ W₂) : T.comassMassOn W₁ ≤ T.comassMassOn W₂ := by
  apply sSup_le_sSup
  rintro z ⟨omega, homega, rfl⟩
  exact ⟨omega, ⟨homega.1.trans hW, homega.2⟩, rfl⟩

theorem AlgebraicCurrent.isOpen_zeroRegion {n : ℕ} (T : AlgebraicCurrent E n) :
    IsOpen T.zeroRegion := by
  apply isOpen_sUnion
  intro W hW
  exact hW.1

theorem AlgebraicCurrent.isClosed_support {n : ℕ} (T : AlgebraicCurrent E n) :
    IsClosed T.support :=
  T.isOpen_zeroRegion.isClosed_compl

section IntegerRectifiable

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] in
theorem IntegerRectifiableCurrent.tangent_dimension {n : ℕ}
    (T : IntegerRectifiableCurrent (F := F) n) :
    ∀ᵐ x ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n).restrict T.carrier,
      Module.finrank ℝ (T.tangent x) = n :=
  T.approximate_tangent.mono fun _ hx ↦ hx.finrank_eq

theorem IntegerRectifiableCurrent.action_apply {n : ℕ}
    (T : IntegerRectifiableCurrent (F := F) n) (omega : TestForm F n) :
    T.action omega =
      ∫ x in T.carrier, (T.multiplicity x : ℝ) *
        (omega : EuclideanForm F n) x (T.frame x) ∂μHE[n] :=
  rfl

end IntegerRectifiable

section RectifiableTriples

variable {P : ℕ}

def CurrentOn.IsIntegral {U : Set (EuclideanSpace ℝ (Fin P))} {m : ℕ}
    (T : CurrentOn U (m + 1)) : Prop :=
  T.IsIntegerMultiplicity ∧ T.boundary.IsIntegerMultiplicity

def CurrentOn.IsSlice {U : Set (EuclideanSpace ℝ (Fin P))} {m : ℕ}
    (T : CurrentOn U (m + 1)) (f : EuclideanSpace ℝ (Fin P) → ℝ)
    (t : ℝ) (S : CurrentOn U m) : Prop :=
  ∃ (A : CurrentOn U (m + 1)) (B : CurrentOn U m),
    T.IsRestriction {x | x ∈ U ∧ f x < t} A ∧
    T.boundary.IsRestriction {x | x ∈ U ∧ f x < t} B ∧
    ∀ omega : TestFormOn U m, S omega = A.boundary omega - B omega

end RectifiableTriples

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
