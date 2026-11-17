module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality
public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Manifold
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

universe u v

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)

theorem scaledSplittingRank_completion_eq
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ x, 0 < ρ x) (β : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    (hβR : ∀ k ≤ 3, (β k)⁻¹ ≤ R) (q : W.pieceInterior ⊤)
    (hq : ENNReal.ofReal (4 * (R * ρ q) + 5) ≤ distanceToBoundary W g q) :
    have := Seifert.connectedSpace_pieceInterior_top W
    @scaledSplittingRank.{u, v} (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
        (fun x => ρ x) (fun x => hρ x) β q =
      @scaledSplittingRank.{u, v} W.Carrier (inducedMetricSpace g) ρ hρ β q.val := by
  have := Seifert.connectedSpace_pieceInterior_top W
  have hRρ : 0 ≤ R * ρ q := (mul_pos hR (hρ q)).le
  have hq1 : ENNReal.ofReal (R * ρ q + 5) ≤ distanceToBoundary W g q :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hq
  have hball := image_val_riemannianBallOf_completion W g ĝ heq q hRρ hq1
  have hballN : @ball (W.pieceInterior ⊤) (inducedMetricSpace ĝ).toPseudoMetricSpace q
      (R * ρ q) = riemannianBallOf ĝ q (R * ρ q) := inducedMetricSpace_ball ĝ q _
  have hballW : @ball W.Carrier (inducedMetricSpace g).toPseudoMetricSpace q.val (R * ρ q) =
      riemannianBallOf g q.val (R * ρ q) := inducedMetricSpace_ball g q.val _
  refine scaledSplittingRank_eq_of_ballIsometry (inducedMetricSpace g) (inducedMetricSpace ĝ)
    Subtype.val rfl ρ hρ (fun x => ρ x) (fun x => hρ x) rfl β hR hβR ?_ ?_
  · intro x hx y hy
    rw [hballN] at hx hy
    have h4 : R * ρ q = 4 * (R * ρ q) / 4 := by ring
    rw [h4] at hx hy
    have h := riemannianEDistOf_completion_eq W g ĝ heq q (by linarith) hq hx hy
    rw [inducedMetricSpace_dist g, inducedMetricSpace_dist ĝ, h]
  · rw [hballN, hballW, hball]

end DifferentialGeometry.Geometry.Collapse
