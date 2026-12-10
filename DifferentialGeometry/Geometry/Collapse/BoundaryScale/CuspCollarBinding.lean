module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollar
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspVolumeTransfer

public section

set_option autoImplicit false

noncomputable section

open Set Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem NearlyCuspidalBoundary.ballVolume_le_thousand {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) (i : Fin B.count)
    {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96) {r : ℝ} (hr : r ≤ 1) :
    DifferentialGeometry.Geometry.Measure.ballVolume g ((B.collar i).toFun p) r ≤ ENNReal.ofReal (1000 * δ ^ 2 * r) :=
  B.ballVolume_le_of_volume_transfer hδ i (fun _ hS hSd =>
    ((B.collar i).volume_transfer (B.collar i).delta_nonneg (by linarith) hS hSd).2) hp hr

theorem NearlyCuspidalBoundary.ballVolume_le_thousand_of_distanceToBoundary_le_ten
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) {p : W.Carrier}
    (hp : distanceToBoundary W g p ≤ ENNReal.ofReal 10) :
    ∀ a : ℝ, 0 < a → a ≤ 1 → DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a) :=
  B.ballVolume_le_of_distanceToBoundary_le_ten hδ (fun i _ hS hSd =>
    ((B.collar i).volume_transfer (B.collar i).delta_nonneg (by linarith) hS hSd).2) hp

theorem boundary_curvature_and_volume_bounds_of_pinching
    (hpinch : ∃ δ₁ > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ) (X : Set W.Carrier) (e : CuspEmbedding W g K δ X), 2 ≤ K → 0 ≤ δ →
      δ ≤ δ₁ → ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 → ∀ u w : TangentSpace W.model (e.toFun q),
        -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
            metricRm04StandardAt g (e.toFun q) u w w u ∧
          metricRm04StandardAt g (e.toFun q) u w w u ≤
            -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2)) :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → NearlyCuspidalBoundary W g K δ →
      (∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
        1 ≤ CurvatureRadius.curvatureRadius g p ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
          DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a)) ∧
      (ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
        CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3) :=
  boundary_curvature_and_volume_bounds_of_pinching_of_volume_transfer hpinch
    fun _ _ _ _ _ e h0 h1 _ hS hSd => (e.volume_transfer h0 h1 hS hSd).2

end DifferentialGeometry.Geometry.Collapse
