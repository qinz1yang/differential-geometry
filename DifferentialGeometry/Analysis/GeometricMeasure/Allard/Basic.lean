/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure

namespace Allard

def graphOver {n ℓ : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin (n + ℓ))) :=
  (fun x => EuclideanSpace.finAddEquivProd.symm (x, u x)) '' D

def horizontalPlane (n ℓ : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))) :=
  Submodule.span ℝ (range fun i : Fin n => EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ))

def rotatedPlane {n ℓ : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))) :=
  (horizontalPlane n ℓ).map q.toLinearEquiv.toLinearMap

def scaledC1AlphaNorm {n ℓ : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (B : Set (EuclideanSpace ℝ (Fin n))) (α ρ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ρ)⁻¹ * (⨆ x ∈ B, ‖u x‖ₑ) +
    (⨆ x ∈ B, ENNReal.ofReal (Real.sqrt
      ((fderivWithin ℝ u B x).hilbertSchmidtInner (fderivWithin ℝ u B x)))) +
    ENNReal.ofReal ρ ^ α * ⨆ x ∈ B, ⨆ y ∈ B, ⨆ (_ : x ≠ y),
      ENNReal.ofReal (Real.sqrt
        ((fderivWithin ℝ u B x - fderivWithin ℝ u B y).hilbertSchmidtInner
          (fderivWithin ℝ u B x - fderivWithin ℝ u B y)) / ‖x - y‖ ^ α)

end Allard

namespace Varifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}

def tiltExcess (V : Varifold n U) (ξ : E) (σ : ℝ) (T : Grassmannian n E) : ℝ≥0∞ :=
  (ENNReal.ofReal σ ^ n)⁻¹ *
    ∫⁻ z in closedBall ξ σ ×ˢ (univ : Set (Grassmannian n E)),
      ENNReal.ofReal ((z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection)) ∂V.toMeasure

def scaledLpNorm (V : Varifold n U) (H : E → E) (p : ℝ) (ξ : E) (σ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal σ ^ (p - n) * ∫⁻ x in closedBall ξ σ, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p)

def tiltExcessStar (V : Varifold n U) (H : E → E) (p δ : ℝ) (ξ : E) (σ : ℝ)
    (T : Grassmannian n E) : ℝ≥0∞ :=
  max (V.tiltExcess ξ σ T) ((ENNReal.ofReal δ)⁻¹ * V.scaledLpNorm H p ξ σ ^ 2)

def heightSup (V : Varifold n U) (ξ : E) (σ : ℝ) (T : Grassmannian n E) : ℝ≥0∞ :=
  ⨆ x ∈ V.supportInDomain ∩ closedBall ξ σ,
    ENNReal.ofReal (infDist (x - ξ) (T.toSubmodule : Set E))

def allardHypotheses (V : Varifold n U) (H : E → E) (p δ ρ : ℝ) : Prop :=
  0 < ρ ∧ V.hasMeanCurvature H ∧
    (∃ (M : Set E) (θ : E → ℝ), V.isVarifoldOf M θ ∧
      ∀ᵐ x ∂((μHE[n] : Measure E).restrict M), 1 ≤ θ x) ∧
    (0 : E) ∈ V.supportInDomain ∧ closedBall (0 : E) ρ ⊆ U ∧
    V.weight (closedBall 0 ρ) ≤ ENNReal.ofReal ((1 + δ) *
      (DifferentialGeometry.Geometry.Comparison.Volume.Model.euclideanUnitBallVolume n * ρ ^ n)) ∧
    V.scaledLpNorm H p 0 ρ ≤ ENNReal.ofReal δ

def regularSet (V : Varifold n U) : Set E :=
  {ξ | ξ ∈ V.supportInDomain ∧ ∃ ρ > 0,
    Submanifold.IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1
      (ball ξ ρ ∩ V.supportInDomain)}

end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure

end
