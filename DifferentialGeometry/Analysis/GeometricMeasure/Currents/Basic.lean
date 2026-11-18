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

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal MeasureTheory Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def testFormSubmodule (n : ℕ) : Submodule ℝ (EuclideanForm E n) where
  carrier := IsTestForm
  zero_mem' := by
    change IsSmoothForm (0 : EuclideanForm E n) ∧
      HasCompactSupport (0 : EuclideanForm E n)
    constructor
    · change ContDiff ℝ ∞ (fun _ : E ↦ (0 : Covector E n))
      exact contDiff_const
    · simp [HasCompactSupport]
  add_mem' := by
    intro omega eta homega heta
    change IsSmoothForm omega ∧ HasCompactSupport omega at homega
    change IsSmoothForm eta ∧ HasCompactSupport eta at heta
    rcases homega with ⟨homega, hcomega⟩
    rcases heta with ⟨heta, hceta⟩
    exact ⟨homega.add heta, hcomega.add hceta⟩
  smul_mem' := by
    intro c omega homega
    change IsSmoothForm omega ∧ HasCompactSupport omega at homega
    rcases homega with ⟨homega, hcomega⟩
    exact ⟨homega.const_smul c, hcomega.smul_left⟩

abbrev TestForm (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  testFormSubmodule (E := E) n

abbrev AlgebraicCurrent (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  TestForm E n →ₗ[ℝ] ℝ

def TestFormConverges {n : ℕ} (omegaSeq : ℕ → TestForm E n)
    (omega : TestForm E n) : Prop :=
  ∃ K : Set E, IsCompact K ∧
    (∀ j, tsupport (omegaSeq j : EuclideanForm E n) ⊆ K) ∧
    tsupport (omega : EuclideanForm E n) ⊆ K ∧
    ∀ k : ℕ,
      TendstoUniformlyOn
        (fun j x ↦ iteratedFDeriv ℝ k (omegaSeq j : EuclideanForm E n) x)
        (fun x ↦ iteratedFDeriv ℝ k (omega : EuclideanForm E n) x) atTop K

structure Current (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) where
  toAlgebraicCurrent : AlgebraicCurrent E n
  continuous' : ∀ (omegaSeq : ℕ → TestForm E n) (omega : TestForm E n),
    TestFormConverges omegaSeq omega →
      Tendsto (fun j ↦ toAlgebraicCurrent (omegaSeq j)) atTop (𝓝 (toAlgebraicCurrent omega))

instance {n : ℕ} : CoeFun (Current E n) (fun _ ↦ TestForm E n → ℝ) :=
  ⟨fun T ↦ T.toAlgebraicCurrent⟩

def testFormOnSubmodule (U : Set E) (n : ℕ) :
    Submodule ℝ (EuclideanForm E n) where
  carrier := fun omega ↦ IsTestForm omega ∧ tsupport omega ⊆ U
  zero_mem' := by
    constructor
    · change IsSmoothForm (0 : EuclideanForm E n) ∧
        HasCompactSupport (0 : EuclideanForm E n)
      exact ⟨by change ContDiff ℝ ∞ (fun _ : E ↦ (0 : Covector E n)); exact contDiff_const,
        by simp [HasCompactSupport]⟩
    · simp
  add_mem' := by
    intro omega eta homega heta
    rcases homega with ⟨⟨homega, hcomega⟩, hsomega⟩
    rcases heta with ⟨⟨heta, hceta⟩, hseta⟩
    exact ⟨⟨homega.add heta, hcomega.add hceta⟩,
      (tsupport_add omega eta).trans (union_subset hsomega hseta)⟩
  smul_mem' := by
    intro c omega homega
    rcases homega with ⟨⟨homega, hcomega⟩, hsomega⟩
    exact ⟨⟨homega.const_smul c, hcomega.smul_left⟩,
      (tsupport_smul_subset_right (fun _ : E ↦ c) omega).trans hsomega⟩

abbrev TestFormOn (U : Set E) (n : ℕ) :=
  testFormOnSubmodule (E := E) U n

abbrev AlgebraicCurrentOn (U : Set E) (n : ℕ) :=
  TestFormOn (E := E) U n →ₗ[ℝ] ℝ

def TestFormOnConverges {U : Set E} {n : ℕ}
    (omegaSeq : ℕ → TestFormOn (E := E) U n)
    (omega : TestFormOn (E := E) U n) : Prop :=
  ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
    (∀ j, tsupport (omegaSeq j : EuclideanForm E n) ⊆ K) ∧
    tsupport (omega : EuclideanForm E n) ⊆ K ∧
    ∀ k : ℕ,
      TendstoUniformlyOn
        (fun j x ↦ iteratedFDeriv ℝ k (omegaSeq j : EuclideanForm E n) x)
        (fun x ↦ iteratedFDeriv ℝ k (omega : EuclideanForm E n) x) atTop K

structure CurrentOn (U : Set E) (n : ℕ) where
  toAlgebraicCurrent : AlgebraicCurrentOn (E := E) U n
  continuous' : ∀ (omegaSeq : ℕ → TestFormOn (E := E) U n),
    TestFormOnConverges omegaSeq 0 →
      Tendsto (fun j ↦ toAlgebraicCurrent (omegaSeq j)) atTop (nhds 0)

instance {U : Set E} {n : ℕ} :
    CoeFun (CurrentOn (E := E) U n)
      (fun _ ↦ TestFormOn (E := E) U n → ℝ) :=
  ⟨fun T ↦ T.toAlgebraicCurrent⟩

def WeaklyConvergesOn {U : Set E} {n : ℕ}
    (Tseq : ℕ → CurrentOn (E := E) U n)
    (T : CurrentOn (E := E) U n) : Prop :=
  ∀ omega, Tendsto (fun j ↦ Tseq j omega) atTop (nhds (T omega))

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

instance {U : Set E} {n : ℕ} : Zero (CurrentOn (E := E) U n) :=
  ⟨{ toAlgebraicCurrent := 0
     continuous' := fun _ _ ↦ tendsto_const_nhds }⟩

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

def CurrentBoundarySpace (U : Set E) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => CurrentOn (E := E) U n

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

def AlgebraicCurrent.WeaklyConverges {n : ℕ}
    (Tseq : ℕ → AlgebraicCurrent E n) (T : AlgebraicCurrent E n) : Prop :=
  ∀ omega, Tendsto (fun j ↦ Tseq j omega) atTop (𝓝 (T omega))

theorem AlgebraicCurrent.WeaklyConverges.boundary {n : ℕ}
    {Tseq : ℕ → AlgebraicCurrent E (n + 1)}
    {T : AlgebraicCurrent E (n + 1)}
    (h : AlgebraicCurrent.WeaklyConverges Tseq T) :
    AlgebraicCurrent.WeaklyConverges (fun j ↦ (Tseq j).boundary) T.boundary := by
  intro omega
  exact h ((extDerivTest n) omega)

def algebraicMassAdmissible (n : ℕ) (W : Set E) : Set (TestForm E n) :=
  {omega | tsupport (omega : EuclideanForm E n) ⊆ W ∧
    ∀ x, ‖(omega : EuclideanForm E n) x‖ ≤ 1}

def AlgebraicCurrent.comassMassOn {n : ℕ} (T : AlgebraicCurrent E n) (W : Set E) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal ∘ abs ∘ T '' algebraicMassAdmissible n W)

theorem AlgebraicCurrent.comassMassOn_mono {n : ℕ} (T : AlgebraicCurrent E n) {W₁ W₂ : Set E}
    (hW : W₁ ⊆ W₂) : T.comassMassOn W₁ ≤ T.comassMassOn W₂ := by
  apply sSup_le_sSup
  rintro z ⟨omega, homega, rfl⟩
  exact ⟨omega, ⟨homega.1.trans hW, homega.2⟩, rfl⟩

def AlgebraicCurrent.comassMass {n : ℕ} (T : AlgebraicCurrent E n) : ℝ≥0∞ :=
  T.comassMassOn univ

def AlgebraicCurrent.VanishesOn {n : ℕ} (T : AlgebraicCurrent E n) (W : Set E) : Prop :=
  ∀ omega : TestForm E n, tsupport (omega : EuclideanForm E n) ⊆ W → T omega = 0

def AlgebraicCurrent.zeroRegion {n : ℕ} (T : AlgebraicCurrent E n) : Set E :=
  ⋃₀ {W : Set E | IsOpen W ∧ IsCompact (closure W) ∧ T.VanishesOn W}

def AlgebraicCurrent.support {n : ℕ} (T : AlgebraicCurrent E n) : Set E :=
  (T.zeroRegion)ᶜ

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

structure IntegerRectifiableCurrent (n : ℕ) where
  carrier : Set F
  nullMeasurable_carrier : NullMeasurableSet carrier (μHE[n] : Measure F)
  rectifiable_carrier : Rectifiable.CountablyRectifiable n carrier
  multiplicity : F → ℕ
  measurable_multiplicity : Measurable multiplicity
  positive_multiplicity : ∀ᵐ x
    ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n).restrict carrier,
      multiplicity x ≠ 0
  locallyIntegrable_multiplicity : MeasureTheory.LocallyIntegrable
    (carrier.indicator fun x ↦ (multiplicity x : ℝ))
      (MeasureTheory.Measure.euclideanHausdorffMeasure n)
  tangent : F → Submodule ℝ F
  approximate_tangent : ∀ᵐ x
    ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n).restrict carrier,
      Rectifiable.HasApproximateTangentSpaceAt n carrier x (tangent x)
  frame : F → Fin n → F
  measurable_frame : ∀ i, Measurable (fun x ↦ frame x i)
  frame_orthonormal : ∀ᵐ x
    ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n).restrict carrier,
      Orthonormal ℝ (frame x)
  frame_spans_tangent : ∀ᵐ x
    ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n).restrict carrier,
      Submodule.span ℝ (range (frame x)) = tangent x

theorem IntegerRectifiableCurrent.tangent_dimension {n : ℕ}
    (T : IntegerRectifiableCurrent (F := F) n) :
    ∀ᵐ x ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n).restrict T.carrier,
      Module.finrank ℝ (T.tangent x) = n :=
  T.approximate_tangent.mono fun _ hx ↦ hx.finrank_eq

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem continuous_covector_eval (n : ℕ) :
    Continuous (fun p : Covector F n × (Fin n → F) ↦ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨c₀, v₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M₁ : ℝ := (‖c₀‖ + 1) * n * (‖v₀‖ + 1) ^ (n - 1)
  let M₂ : ℝ := ∏ i : Fin n, ‖v₀ i‖
  have hM : 0 < M₁ + M₂ + 1 := by positivity
  refine ⟨min 1 (ε / (M₁ + M₂ + 1)), lt_min one_pos (div_pos hε hM), ?_⟩
  rintro ⟨c, v⟩ hdist
  have hlt1 : dist c c₀ < 1 := (le_max_left _ _ |>.trans_lt hdist).trans_le (min_le_left _ _)
  have hlt2 : dist v v₀ < 1 := (le_max_right _ _ |>.trans_lt hdist).trans_le (min_le_left _ _)
  have hc_le : ‖c‖ ≤ ‖c₀‖ + 1 := by
    have := norm_sub_norm_le c c₀
    rw [← dist_eq_norm] at this
    linarith
  have hv_le : max ‖v‖ ‖v₀‖ ≤ ‖v₀‖ + 1 := by
    apply max_le _ (by linarith)
    have := norm_sub_norm_le v v₀
    rw [← dist_eq_norm] at this
    linarith
  have h1 : ‖c v - c v₀‖ ≤ M₁ * dist v v₀ := by
    have hsub := ContinuousAlternatingMap.norm_image_sub_le c v v₀
    rw [Fintype.card_fin, ← dist_eq_norm, ← dist_eq_norm] at hsub
    refine hsub.trans ?_
    dsimp [M₁]
    gcongr
  have h2 : ‖c v₀ - c₀ v₀‖ ≤ M₂ * dist c c₀ := by
    have hsub : ‖(c - c₀) v₀‖ ≤ ‖c - c₀‖ * ∏ i, ‖v₀ i‖ :=
      ContinuousAlternatingMap.le_opNorm (c - c₀) v₀
    simpa [M₂, dist_eq_norm, mul_comm] using hsub
  have hdelta : dist (c, v) (c₀, v₀) < ε / (M₁ + M₂ + 1) :=
    hdist.trans_le (min_le_right _ _)
  have hdc : dist c c₀ < ε / (M₁ + M₂ + 1) :=
    (le_max_left _ _).trans_lt hdelta
  have hdv : dist v v₀ < ε / (M₁ + M₂ + 1) :=
    (le_max_right _ _).trans_lt hdelta
  rw [Real.dist_eq]
  calc ‖c v - c₀ v₀‖ = ‖(c v - c v₀) + (c v₀ - c₀ v₀)‖ := by ring_nf
    _ ≤ ‖c v - c v₀‖ + ‖c v₀ - c₀ v₀‖ := norm_add_le _ _
    _ ≤ M₁ * dist v v₀ + M₂ * dist c c₀ := add_le_add h1 h2
    _ ≤ (M₁ + M₂) * (ε / (M₁ + M₂ + 1)) := by
        have hM1 : 0 ≤ M₁ := by positivity
        have hM2 : 0 ≤ M₂ := by positivity
        nlinarith
    _ < (M₁ + M₂ + 1) * (ε / (M₁ + M₂ + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hM)
    _ = ε := mul_div_cancel₀ ε hM.ne'

private theorem IntegerRectifiableCurrent.integrableOn_pairing_bound {n : ℕ}
    (T : IntegerRectifiableCurrent (F := F) n)
    {omega : EuclideanForm F n} (homega : IsSmoothForm omega)
    {K : Set F} (hK : IsCompact K) (hsupp : tsupport omega ⊆ K)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x ∈ K, ‖omega x‖ ≤ C) :
    MeasureTheory.IntegrableOn
      (fun x ↦ (T.multiplicity x : ℝ) * omega x (T.frame x))
      T.carrier (μHE[n] : Measure F) ∧
      |∫ x in T.carrier, (T.multiplicity x : ℝ) * omega x (T.frame x) ∂μHE[n]| ≤
        C * ∫ x in K, T.carrier.indicator (fun y ↦ (T.multiplicity y : ℝ)) x ∂μHE[n] := by
  let μ : Measure F := (μHE[n] : Measure F)
  let θ : F → ℝ := T.carrier.indicator (fun x ↦ (T.multiplicity x : ℝ))
  have hKint : Integrable (K.indicator θ) μ :=
    (T.locallyIntegrable_multiplicity.integrableOn_isCompact hK).integrable_indicator
      hK.measurableSet
  have hmeas_frame : Measurable T.frame := measurable_pi_iff.mpr T.measurable_frame
  have hcont_pair : Continuous (fun p : F × (Fin n → F) ↦ omega p.1 p.2) :=
    (continuous_covector_eval (F := F) n).comp (homega.continuous.comp continuous_fst |>.prodMk continuous_snd)
  have hmeas_pair : Measurable (fun x ↦ omega x (T.frame x)) :=
    hcont_pair.measurable.comp (measurable_id.prodMk hmeas_frame)
  have hmeas : Measurable (fun x ↦ (T.multiplicity x : ℝ) * omega x (T.frame x)) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp T.measurable_multiplicity).mul hmeas_pair
  have hbound_ae : ∀ᵐ x ∂μ.restrict T.carrier,
      ‖(T.multiplicity x : ℝ) * omega x (T.frame x)‖ ≤ C * K.indicator θ x := by
    filter_upwards [T.frame_orthonormal, ae_restrict_mem₀ T.nullMeasurable_carrier] with x horth hxT
    by_cases hxK : x ∈ K
    · have hnorm_prod : ∏ i : Fin n, ‖T.frame x i‖ = 1 :=
        Finset.prod_eq_one fun i _ ↦ horth.1 i
      have hpair_bd : |omega x (T.frame x)| ≤ C := by
        calc |omega x (T.frame x)| = ‖omega x (T.frame x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖omega x‖ * ∏ i, ‖T.frame x i‖ := ContinuousAlternatingMap.le_opNorm _ _
          _ = ‖omega x‖ := by rw [hnorm_prod, mul_one]
          _ ≤ C := hbd x hxK
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      simp only [Set.indicator_of_mem hxK, θ, Set.indicator_of_mem hxT]
      calc (T.multiplicity x : ℝ) * |omega x (T.frame x)|
          ≤ (T.multiplicity x : ℝ) * C := mul_le_mul_of_nonneg_left hpair_bd (Nat.cast_nonneg _)
        _ = C * (T.multiplicity x : ℝ) := mul_comm _ _
    · have hzero : omega x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxK (hsupp h))
      simp only [hzero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero, norm_zero,
        Set.indicator_of_notMem hxK]
      exact le_rfl
  have hint : IntegrableOn (fun x ↦ (T.multiplicity x : ℝ) * omega x (T.frame x)) T.carrier μ :=
    (hKint.const_mul C).restrict.mono' hmeas.aestronglyMeasurable hbound_ae
  refine ⟨hint, ?_⟩
  have hle_int :
      |∫ x in T.carrier, (T.multiplicity x : ℝ) * omega x (T.frame x) ∂μ| ≤
        ∫ x in T.carrier, C * K.indicator θ x ∂μ := by
    calc |∫ x in T.carrier, (T.multiplicity x : ℝ) * omega x (T.frame x) ∂μ|
        = ‖∫ x in T.carrier, (T.multiplicity x : ℝ) * omega x (T.frame x) ∂μ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in T.carrier, ‖(T.multiplicity x : ℝ) * omega x (T.frame x)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in T.carrier, C * K.indicator θ x ∂μ :=
          integral_mono_ae hint.norm (hKint.const_mul C).restrict hbound_ae
  have hsub_le : ∫ x in T.carrier, C * K.indicator θ x ∂μ ≤ ∫ x, C * K.indicator θ x ∂μ := by
    apply setIntegral_le_integral (hKint.const_mul C)
    exact Eventually.of_forall fun x ↦ mul_nonneg hC (Set.indicator_nonneg (fun y _ ↦ by
      dsimp [θ]
      exact Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) y) x)
  have heqK : ∫ x, C * K.indicator θ x ∂μ = C * ∫ x in K, θ x ∂μ := by
    rw [integral_const_mul, integral_indicator hK.measurableSet]
  exact hle_int.trans (hsub_le.trans_eq heqK)

private theorem IntegerRectifiableCurrent.integrableOn_pairing {n : ℕ}
    (T : IntegerRectifiableCurrent (F := F) n)
    {omega : EuclideanForm F n} (homega : IsTestForm omega) :
    MeasureTheory.IntegrableOn
      (fun x ↦ (T.multiplicity x : ℝ) * omega x (T.frame x))
      T.carrier (μHE[n] : Measure F) := by
  obtain ⟨C, hC⟩ := homega.2.exists_bound_of_continuousOn homega.1.continuous.continuousOn
  exact (T.integrableOn_pairing_bound homega.1 homega.2 Subset.rfl (le_max_right C 0)
    (fun x hx ↦ (hC x hx).trans (le_max_left _ _))).1

def IntegerRectifiableCurrent.action {n : ℕ}
    (T : IntegerRectifiableCurrent (F := F) n) : Current F n where
  toAlgebraicCurrent :=
    { toFun := fun omega ↦
        ∫ x in T.carrier, (T.multiplicity x : ℝ) *
          (omega : EuclideanForm F n) x (T.frame x) ∂μHE[n]
      map_add' := fun omega eta ↦ by
        have h1 := T.integrableOn_pairing omega.property
        have h2 := T.integrableOn_pairing eta.property
        have heq : (fun x ↦ (T.multiplicity x : ℝ) * ((omega + eta : TestForm F n) :
            EuclideanForm F n) x (T.frame x)) =
            fun x ↦ (T.multiplicity x : ℝ) * (omega : EuclideanForm F n) x (T.frame x) +
              (T.multiplicity x : ℝ) * (eta : EuclideanForm F n) x (T.frame x) := by
          ext x
          simp [mul_add]
        rw [heq]
        exact integral_add h1 h2
      map_smul' := fun c omega ↦ by
        have heq : (fun x ↦ (T.multiplicity x : ℝ) * ((c • omega : TestForm F n) :
            EuclideanForm F n) x (T.frame x)) =
            fun x ↦ c * ((T.multiplicity x : ℝ) * (omega : EuclideanForm F n) x (T.frame x)) := by
          ext x
          simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
            smul_eq_mul]
          ring
        rw [heq, integral_const_mul]
        rfl }
  continuous' := fun omegaSeq omega hconv ↦ by
    rcases hconv with ⟨K, hK, hseq, homega, hderiv⟩
    have h0 := Metric.tendstoUniformlyOn_iff.mp (hderiv 0)
    let M : ℝ := ∫ x in K, T.carrier.indicator (fun y ↦ (T.multiplicity y : ℝ)) x ∂μHE[n]
    have hMnn : 0 ≤ M :=
      setIntegral_nonneg hK.measurableSet fun x _ ↦
        Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (M + 1) := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h0 (ε / (M + 1)) hδ)
    refine ⟨N, fun j hj ↦ ?_⟩
    let d : EuclideanForm F n := (omegaSeq j : EuclideanForm F n) - (omega : EuclideanForm F n)
    have hd_smooth : IsSmoothForm d := (omegaSeq j).property.1.sub omega.property.1
    have hd_supp : tsupport d ⊆ K := (tsupport_sub _ _).trans (union_subset (hseq j) homega)
    have hd_bd : ∀ x ∈ K, ‖d x‖ ≤ ε / (M + 1) := by
      intro x hx
      have hx0 := hN j hj x hx
      rw [dist_comm] at hx0
      have hnorm : ‖d x‖ =
          dist (iteratedFDeriv ℝ 0 (omegaSeq j : EuclideanForm F n) x)
            (iteratedFDeriv ℝ 0 (omega : EuclideanForm F n) x) := by
        rw [dist_eq_norm]
        change ‖(omegaSeq j : EuclideanForm F n) x - (omega : EuclideanForm F n) x‖ =
          ‖iteratedFDeriv ℝ 0 (omegaSeq j : EuclideanForm F n) x -
            iteratedFDeriv ℝ 0 (omega : EuclideanForm F n) x‖
        have he :
            iteratedFDeriv ℝ 0 (omegaSeq j : EuclideanForm F n) x -
              iteratedFDeriv ℝ 0 (omega : EuclideanForm F n) x =
              (continuousMultilinearCurryFin0 ℝ F (Covector F n)).symm (d x) := by
          ext v
          simp [d]
        rw [he, LinearIsometryEquiv.norm_map]
        rfl
      rw [hnorm]
      exact hx0.le
    have hbd := (T.integrableOn_pairing_bound hd_smooth hK hd_supp hδ.le hd_bd).2
    have h1 := T.integrableOn_pairing (omegaSeq j).property
    have h2 := T.integrableOn_pairing omega.property
    have hdiff :
        (∫ x in T.carrier, (T.multiplicity x : ℝ) *
            (omegaSeq j : EuclideanForm F n) x (T.frame x) ∂μHE[n]) -
          (∫ x in T.carrier, (T.multiplicity x : ℝ) *
            (omega : EuclideanForm F n) x (T.frame x) ∂μHE[n]) =
          ∫ x in T.carrier, (T.multiplicity x : ℝ) * d x (T.frame x) ∂μHE[n] := by
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [d, mul_sub]
    rw [Real.dist_eq]
    change |(∫ x in T.carrier, (T.multiplicity x : ℝ) *
        (omegaSeq j : EuclideanForm F n) x (T.frame x) ∂μHE[n]) -
      (∫ x in T.carrier, (T.multiplicity x : ℝ) *
        (omega : EuclideanForm F n) x (T.frame x) ∂μHE[n])| < ε
    rw [hdiff]
    calc |∫ x in T.carrier, (T.multiplicity x : ℝ) * d x (T.frame x) ∂μHE[n]|
        ≤ (ε / (M + 1)) * M := hbd
      _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) hδ
      _ = ε := div_mul_cancel₀ ε (by positivity)

theorem IntegerRectifiableCurrent.action_apply {n : ℕ}
    (T : IntegerRectifiableCurrent (F := F) n) (omega : TestForm F n) :
    T.action omega =
      ∫ x in T.carrier, (T.multiplicity x : ℝ) *
        (omega : EuclideanForm F n) x (T.frame x) ∂μHE[n] :=
  rfl

end IntegerRectifiable

section RectifiableTriples

variable {P : ℕ}

structure IsRectifiableTriple (U : Set (EuclideanSpace ℝ (Fin P))) (n : ℕ)
    (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) : Prop where
  subset : M ⊆ U
  nullMeasurableSet : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
  countablyRectifiable : Rectifiable.CountablyRectifiable n M
  pos : ∀ x ∈ M, 0 < θ x
  integrableOn : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
    IntegrableOn θ (M ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
  aestronglyMeasurable :
    AEStronglyMeasurable ξ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M)
  orients : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
    ∃ τ : Fin n → EuclideanSpace ℝ (Fin P),
      Orthonormal ℝ τ ∧
      Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x (Submodule.span ℝ (range τ)) ∧
      (ξ x = simpleNVector τ ∨ ξ x = -simpleNVector τ)

def rectifiableCurrentIntegral (n : ℕ)
    (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n)
    (omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) : ℝ :=
  ∫ x in M, θ x * ξ x (omega x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))

def CurrentOn.IsRectifiable {U : Set (EuclideanSpace ℝ (Fin P))} {n : ℕ}
    (T : CurrentOn U n) : Prop :=
  ∃ (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n),
    IsRectifiableTriple U n M θ ξ ∧
      ∀ omega : TestFormOn U n, T omega = rectifiableCurrentIntegral n M θ ξ omega

def CurrentOn.IsIntegerMultiplicity {U : Set (EuclideanSpace ℝ (Fin P))} {n : ℕ}
    (T : CurrentOn U n) : Prop :=
  ∃ (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n),
    IsRectifiableTriple U n M θ ξ ∧ (∀ x ∈ M, ∃ k : ℕ, θ x = k) ∧
      ∀ omega : TestFormOn U n, T omega = rectifiableCurrentIntegral n M θ ξ omega

def CurrentOn.IsIntegral {U : Set (EuclideanSpace ℝ (Fin P))} {m : ℕ}
    (T : CurrentOn U (m + 1)) : Prop :=
  T.IsIntegerMultiplicity ∧ T.boundary.IsIntegerMultiplicity

def CurrentOn.IsMeasureRepresentation {U : Set (EuclideanSpace ℝ (Fin P))} {n : ℕ}
    (T : CurrentOn U n) (μ : Measure (EuclideanSpace ℝ (Fin P)))
    (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) : Prop :=
  ∀ omega : TestFormOn U n,
    Integrable (fun x ↦ v x ((omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)) μ ∧
      T omega = ∫ x, v x ((omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ∂μ

def CurrentOn.IsRestriction {U : Set (EuclideanSpace ℝ (Fin P))} {n : ℕ}
    (T : CurrentOn U n) (A : Set (EuclideanSpace ℝ (Fin P)))
    (S : CurrentOn U n) : Prop :=
  MeasurableSet A ∧
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin P)))
      (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n),
      T.IsMeasureRepresentation μ v ∧
        ∀ omega : TestFormOn U n,
          S omega = ∫ x in A, v x ((omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ∂μ

def CurrentOn.IsSlice {U : Set (EuclideanSpace ℝ (Fin P))} {m : ℕ}
    (T : CurrentOn U (m + 1)) (f : EuclideanSpace ℝ (Fin P) → ℝ)
    (t : ℝ) (S : CurrentOn U m) : Prop :=
  ∃ (A : CurrentOn U (m + 1)) (B : CurrentOn U m),
    T.IsRestriction {x | x ∈ U ∧ f x < t} A ∧
    T.boundary.IsRestriction {x | x ∈ U ∧ f x < t} B ∧
    ∀ omega : TestFormOn U m, S omega = A.boundary omega - B omega

def CurrentOn.IsLipschitzPushforward {Q n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin P))} {V : Set (EuclideanSpace ℝ (Fin Q))}
    (T : CurrentOn U n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q))
    (S : CurrentOn V n) : Prop :=
  ∃ (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n)
    (L : EuclideanSpace ℝ (Fin P) →
      (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))),
    IsRectifiableTriple U n M θ ξ ∧
    (∀ omega : TestFormOn U n, T omega = rectifiableCurrentIntegral n M θ ξ omega) ∧
    (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
      ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)),
        Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x Tx →
          ∀ v ∈ Tx, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (L x v) 0) ∧
    ∀ omega : TestFormOn V n, S omega =
      ∫ x in M, θ x * nVectorPushforward n (L x) (ξ x)
        ((omega : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x))
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))

abbrev LatticeFaceIndex (n N : ℕ) := (Fin N → ℤ) × IncreasingMultiIndex n N

def latticeFace {n N : ℕ} (ρ : ℝ) (F : LatticeFaceIndex n N) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ i : Fin N,
    (i ∈ range F.2 → ρ * (F.1 i : ℝ) ≤ x i ∧ x i ≤ ρ * ((F.1 i : ℝ) + 1)) ∧
    (i ∉ range F.2 → x i = ρ * (F.1 i : ℝ))}

def latticeFaceIntegral {n N : ℕ} (ρ : ℝ) (F : LatticeFaceIndex n N)
    (omega : EuclideanForm (EuclideanSpace ℝ (Fin N)) n) : ℝ :=
  ∫ x in latticeFace ρ F, omega x (fun j ↦ EuclideanSpace.single (F.2 j) (1 : ℝ))
    ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))

def CurrentOn.IsLatticeChain {n N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (ρ : ℝ) (β : LatticeFaceIndex n N → ℝ) (Pc : CurrentOn U n) : Prop :=
  ∀ omega : TestFormOn U n, Pc omega = ∑' F, β F * latticeFaceIntegral ρ F omega

end RectifiableTriples

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
