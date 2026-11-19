/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Linear

@[expose] public section
open Function Module Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Submanifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

def IsProperOnInto (φ : E → F) (V : Set E) (W : Set F) : Prop :=
  ∀ K : Set F, IsCompact K → K ⊆ W → IsCompact (V ∩ φ ⁻¹' K)

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsLocalParametrization (r : ℕ∞) (M : Set F)
    (V : Set E) (W : Set F) (φ : E → F) : Prop :=
  IsOpen V ∧ IsOpen W ∧
    ContDiffOn ℝ r φ V ∧
    InjOn φ V ∧
    φ '' V = W ∩ M ∧
    IsProperOnInto φ V W ∧
    ∀ x ∈ V, Injective (fderiv ℝ φ x)

def IsEuclideanSubmanifold (r : ℕ∞) (M : Set F) : Prop :=
  1 ≤ r ∧
    ∀ y ∈ M, ∃ (V : Set E) (W : Set F) (φ : E → F),
      y ∈ W ∧ IsLocalParametrization r M V W φ

def classicalTangentSpace (M : Set F) (y : F) (_hy : y ∈ M) : Set F :=
  {v | ∃ γ : ℝ → F, ContDiffOn ℝ 1 γ (Ioo (-1) 1) ∧ MapsTo γ (Ioo (-1) 1) M ∧
    γ 0 = y ∧ HasDerivAt γ v 0}

theorem IsEuclideanSubmanifold.exists_localParametrization {r : ℕ∞} {M : Set F}
    (h : IsEuclideanSubmanifold (E := E) r M) {y : F} (hy : y ∈ M) :
    ∃ (V : Set E) (W : Set F) (φ : E → F),
      y ∈ W ∧ IsLocalParametrization r M V W φ :=
  h.2 y hy

theorem IsLocalParametrization.isOpen_source {r : ℕ∞} {M : Set F}
    {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ) :
    IsOpen V :=
  h.1

theorem IsLocalParametrization.isOpen_target {r : ℕ∞} {M : Set F}
    {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ) :
    IsOpen W :=
  h.2.1

theorem IsLocalParametrization.contDiffOn {r : ℕ∞} {M : Set F}
    {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ) :
    ContDiffOn ℝ r φ V :=
  h.2.2.1

theorem IsLocalParametrization.isProperOnInto {r : ℕ∞} {M : Set F}
    {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ) :
    IsProperOnInto φ V W :=
  h.2.2.2.2.2.1

theorem IsLocalParametrization.isCompact_source_inter_preimage
    {r : ℕ∞} {M : Set F} {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ)
    (K : Set F) (hK : IsCompact K) (hKW : K ⊆ W) :
    IsCompact (V ∩ φ ⁻¹' K) :=
  h.2.2.2.2.2.1 K hK hKW

theorem IsLocalParametrization.image_eq {r : ℕ∞} {M : Set F}
    {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ) :
    φ '' V = W ∩ M :=
  h.2.2.2.2.1

theorem IsLocalParametrization.injOn {r : ℕ∞} {M : Set F}
    {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ) :
    InjOn φ V :=
  h.2.2.2.1

theorem IsLocalParametrization.injective_fderiv {r : ℕ∞} {M : Set F}
    {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ) {x : E} (hx : x ∈ V) :
    Injective (fderiv ℝ φ x) :=
  h.2.2.2.2.2.2 x hx
noncomputable def parametrizedTangentSpace (φ : E → F) (x : E) :
    Submodule ℝ F :=
  LinearMap.range (fderiv ℝ φ x).toLinearMap

theorem IsLocalParametrization.basis_parametrizedTangentSpace
    {ι : Type*} {r : ℕ∞} {M : Set F}
    {V : Set E} {W : Set F} {φ : E → F}
    (h : IsLocalParametrization r M V W φ) {x : E} (hx : x ∈ V)
    (b : Basis ι ℝ E) :
    ∃ bT : Basis ι ℝ (parametrizedTangentSpace φ x),
      ∀ i, ((bT i : parametrizedTangentSpace φ x) : F) =
        fderiv ℝ φ x (b i) := by
  let e : E ≃ₗ[ℝ] parametrizedTangentSpace φ x :=
    LinearEquiv.ofInjective (fderiv ℝ φ x).toLinearMap (h.injective_fderiv hx)
  refine ⟨b.map e, fun i ↦ ?_⟩
  rfl

end


end DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
