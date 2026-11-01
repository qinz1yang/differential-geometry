import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.UniformConvergence
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.VerticalSegment
import DifferentialGeometry.Geometry.Metric.Approximation.EndpointModel

set_option autoImplicit false

noncomputable section

open Set Filter Metric

namespace DifferentialGeometry.Geometry.Collapse

section PlaneDistance

end PlaneDistance

section Endpoint

variable {N : Type*} [MetricSpace N] {W : Type*} [MetricSpace W]

def edgeEndpointHeight {S : Type*} (Q : S → WithLp 2 (ℝ × ℝ)) (j : N → S)
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) (w : W) : ℝ :=
  (Q (j (Φ.symm (WithLp.toLp 2 ((0 : ℝ), w))))).snd

theorem eventually_edgeSectionHeight_approximate_isometry {M : ℕ → Type*} [∀ i, MetricSpace (M i)]
    (j : ∀ i, N → M i) (q : N)
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcov : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (j i q) R,
      ∃ x ∈ ball q (R + 1), dist (j i x) y < ε)
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {z₀ : W} (hΦq : Φ q = WithLp.toLp 2 ((0 : ℝ), z₀))
    {Δ τ : ℝ} (hΔ : 1 ≤ Δ) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), ∀ y ∈ ball (j i q) (200 * Δ),
      |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hdense : ∀ i, ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ y ∈ ball (j i q) (200 * Δ), dist (Q i y) z ≤ τ * Δ)
    (hcoord : TendstoUniformlyOn (fun i x => (Q i (j i x)).fst)
      (fun x => (Φ x).fst) atTop (closedBall q (100 * Δ))) :
    ∀ᶠ i in atTop,
      edgeEndpointHeight (Q i) (j i) Φ z₀ = 0 ∧
      (∀ w ∈ closedBall z₀ (10 * Δ), 0 ≤ edgeEndpointHeight (Q i) (j i) Φ w) ∧
      (∀ w ∈ closedBall z₀ (10 * Δ), ∀ w' ∈ closedBall z₀ (10 * Δ),
        |dist (edgeEndpointHeight (Q i) (j i) Φ w) (edgeEndpointHeight (Q i) (j i) Φ w') -
          dist w w'| ≤ 2 * τ * Δ) ∧
      ∀ s ∈ Icc (0 : ℝ) (10 * Δ), ∃ w ∈ closedBall z₀ (10 * Δ),
        |edgeEndpointHeight (Q i) (j i) Φ w - s| ≤ 13 * τ * Δ := by
  exact DifferentialGeometry.Geometry.Metric.eventually_endpoint_model_of_metric_approximation
    j q hdist hcov Φ hΦq hΔ hτ hτ1 Q hQp hQdist hheight hdense hcoord

end Endpoint

end DifferentialGeometry.Geometry.Collapse
