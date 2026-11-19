/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Varifold

variable {U : Set E}

def densityAt (μ : Measure E) (n : ℕ) (x : E)
    (hx : ∃ t : ℝ≥0∞, MeasureTheory.HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) Set.univ x t ∧ t ≠ ∞) : ℝ :=
  (Classical.choose hx).toReal

def canonicalCarrier (V : Varifold n U) : Set E :=
  {x ∈ U | ∃ θ : ℝ≥0∞, 0 < θ ∧ θ ≠ ∞ ∧
    MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) Set.univ x θ}

def hasMultiplicityGE (V : Varifold n U) (α : ℝ) : Prop :=
  ∃ M θ, V.isVarifoldOf M θ ∧
    ∀ᵐ x ∂((μHE[n] : Measure E).restrict M), α ≤ θ x

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
