/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Geometry.Euclidean.Volume.Measure

@[expose] public section

open Filter Function MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

universe u

variable {E : Type u}

def CountablyRectifiable
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (M : Set E) : Prop :=
  ∃ M₀ : Set E, μHE[n] M₀ = 0 ∧
    ∃ F : ℕ → EuclideanSpace ℝ (Fin n) → E,
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (F j)) ∧
        M ⊆ M₀ ∪ ⋃ j, range (F j)

noncomputable def blowUp [AddCommGroup E] [Module ℝ E]
    (x : E) (r : ℝ) (y : E) : E :=
  r⁻¹ • (y - x)

def HasApproximateTangentSpaceAt
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (M : Set E) (x : E) (P : Submodule ℝ E) : Prop :=
  finrank ℝ P = n ∧
    ∀ f : C_c(E, ℝ),
      Tendsto
        (fun r : ℝ ↦ ∫ y in blowUp x r '' M, f y ∂μHE[n])
        (𝓝[>] 0)
        (𝓝 (∫ y in (P : Set E), f y ∂μHE[n]))

def IsLocallyIntegrableMultiplicity
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (M : Set E) (θ : E → ℝ) : Prop :=
  NullMeasurableSet M (μHE[n] : Measure E) ∧
    (∀ x ∈ M, 0 < θ x) ∧
      AEMeasurable θ ((μHE[n]).restrict M) ∧
        ∀ K : Set E, IsCompact K → IntegrableOn θ (M ∩ K) μHE[n]

def HasWeightedApproximateTangentSpaceAt
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (M : Set E) (θ : E → ℝ) (x : E) (P : Submodule ℝ E) : Prop :=
  finrank ℝ P = n ∧
    ∀ f : C_c(E, ℝ),
      Tendsto
        (fun r : ℝ ↦
          ∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂μHE[n])
        (𝓝[>] 0)
        (𝓝 (θ x * ∫ y in (P : Set E), f y ∂μHE[n]))

def PurelyUnrectifiable
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (P : Set E) : Prop :=
  ∀ R : Set E, R ⊆ P → CountablyRectifiable n R → μHE[n] R = 0

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
