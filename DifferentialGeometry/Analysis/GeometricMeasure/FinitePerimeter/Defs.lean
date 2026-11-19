/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.Basic
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter

open DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation

def HasLocallyFinitePerimeter {N : ℕ} (U E : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsLocallyBV U (E.indicator fun _ ↦ (1 : ℝ))

def IsGaussGreenPair {N : ℕ} (U E : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  μ Uᶜ = 0 ∧ (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) ∧
    AEStronglyMeasurable ν μ ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧
      ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g →
        HasCompactSupport g → tsupport g ⊆ U →
          ∫ x in E ∩ U, euclideanDivergence g x = -∫ x, inner ℝ (g x) (ν x) ∂μ

noncomputable def normalAverage {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) (_hρ : μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞) :
    EuclideanSpace ℝ (Fin N) :=
  (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ

def reducedBoundary {N : ℕ} (U : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x ∈ U ∧
    (∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞) ∧
    ∃ v : EuclideanSpace ℝ (Fin N),
      Tendsto (fun ρ : {ρ : ℝ // μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞} =>
        normalAverage μ ν x ρ.1 ρ.2) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 v) ∧ ‖v‖ = 1}

noncomputable def reducedNormal {N : ℕ} (U : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ reducedBoundary U μ ν) : EuclideanSpace ℝ (Fin N) :=
  Classical.choose hx.2.2

theorem reducedNormal_spec {N : ℕ} (U : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ reducedBoundary U μ ν) :
    Tendsto (fun ρ : {ρ : ℝ // μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞} =>
        normalAverage μ ν x ρ.1 ρ.2) (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (reducedNormal U μ ν x hx)) ∧ ‖reducedNormal U μ ν x hx‖ = 1 :=
  Classical.choose_spec hx.2.2

end DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter
