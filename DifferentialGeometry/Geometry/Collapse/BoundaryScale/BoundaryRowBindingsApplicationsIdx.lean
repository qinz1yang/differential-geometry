module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindingsIdx

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem standing_eventually :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ)
      (W : ℕ → CompactCarrier.{u}) (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
      (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))) →
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
      (∀ n, Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∀ᶠ n : ℕ in atTop, ∀ p : (W n).Carrier,
        ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale (g n) p (n : ℝ)⁻¹) <
          Curvature.CurvatureRadius.curvatureRadius (g n) p := by
  obtain ⟨δS, hδS, h4⟩ := standing_inequality_and_derivative_bounds_succ.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A W g B hcoll hder
  filter_upwards [eventually_ge_atTop 3] with n hn p
  exact (h4 hδ₀ hδ₀S K hK A W g B hcoll hder n hn p).1

theorem scaled_ball_interior_eventually :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
        (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4 → ∀ b : ℝ,
          ∃ ρ : ∀ n, (W n).Carrier → ℝ, ∀ᶠ n : ℕ in atTop, (∀ p, 0 < ρ n p) ∧
            ∀ p : (W n).Carrier, ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) p →
              riemannianBallOf (g n) p (b * ρ n p) ⊆ (W n).model.interior (W n).Carrier := by
  obtain ⟨δS, hδS, h6⟩ := eventually_exists_smooth_firstVolumeScale_between_and_normalizedCenterMetric_bounds_succ.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A hA W _ g B hcoll hder Λ w hΛ hw hwc b
  obtain ⟨ρ, hev, -⟩ := h6 hδ₀ hδ₀S K hK A hA W g B hcoll hder hΛ hw hwc
  refine ⟨ρ, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * b)
  filter_upwards [hev, eventually_ge_atTop N] with n hn hnN
  obtain ⟨hpos, -, -, -, hcl⟩ := hn
  refine ⟨hpos, fun p hp => ((hcl p).2.2.2.2 hp).2 b ?_⟩
  have : (N : ℝ) ≤ n := by exact_mod_cast hnN
  linarith only [hN, this]

end DifferentialGeometry.Geometry.Collapse
