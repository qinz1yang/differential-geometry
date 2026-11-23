/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.Measure

@[expose] public section

open Filter Metric Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

universe u v

variable {X : Type u} [PseudoMetricSpace X]

noncomputable def dimensionalDensityQuotient
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (A ∩ closedBall x r) / (realUnitBallVolume n hn * ENNReal.ofReal r ^ n)

noncomputable def dimensionalUpperDensity
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) : ℝ≥0∞ :=
  limsup (dimensionalDensityQuotient μ n hn A x) (𝓝[>] (0 : ℝ))

noncomputable def dimensionalLowerDensity
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) : ℝ≥0∞ :=
  liminf (dimensionalDensityQuotient μ n hn A x) (𝓝[>] (0 : ℝ))

def HasDimensionalDensityAt
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) (d : ℝ≥0∞) : Prop :=
  Tendsto (dimensionalDensityQuotient μ n hn A x) (𝓝[>] (0 : ℝ)) (𝓝 d)

def zeroBallRegion (μ : OuterMeasure X) : Set X :=
  {x | ∃ r > 0, μ (closedBall x r) = 0}

noncomputable def outerRelativeDensityQuotient
    (μ ν : OuterMeasure X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (closedBall x r) / ν (closedBall x r)

noncomputable def outerRelativeUpperDensity
    (μ ν : OuterMeasure X) (x : X) : ℝ≥0∞ :=
  limsup (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))

noncomputable def outerRelativeLowerDensity
    (μ ν : OuterMeasure X) (x : X) : ℝ≥0∞ :=
  liminf (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))

noncomputable def relativeDensityQuotient [MeasurableSpace X]
    (μ ν : Measure X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (closedBall x r) / ν (closedBall x r)

noncomputable def relativeUpperDensity [MeasurableSpace X]
    (μ ν : Measure X) (x : X) : ℝ≥0∞ :=
  limsup (relativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))

noncomputable def relativeLowerDensity [MeasurableSpace X]
    (μ ν : Measure X) (x : X) : ℝ≥0∞ :=
  liminf (relativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))

def HasRelativeDensityAt [MeasurableSpace X]
    (μ ν : Measure X) (x : X) (c : ℝ≥0∞) : Prop :=
  Tendsto (relativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ)) (𝓝 c)

end MeasureTheory
