module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

universe u v

variable {M : Type u} [m : MetricSpace M]

def scaledSplittingRank (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) (p : M) : ℕ :=
  @SplittingRank.splittingRank.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p β 3

def scaledSplittingStratum (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ)
    (k : Fin 4) : Set M := {p | scaledSplittingRank.{u, v} ρ hρ β p = k.val}

def rankZeroProductIsometry (X : Type u) [MetricSpace X] :
    X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin 0) × X) :=
  (IsometryEquiv.withLpUniqueProd 2 (EuclideanSpace ℝ (Fin 0)) X).symm

end DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
