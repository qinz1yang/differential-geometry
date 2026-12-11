module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Collapse.GraphManifold

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation DifferentialGeometry.Topology
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_graph_threshold_disj_of_closed_disj {K : ℕ} {A : ℝ → ℝ}
    (hclosed : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        closedCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean)
    (hboundary : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A w₀ →
        ∃ G : RawGraphPresentation W,
          ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        staticCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  obtain ⟨wc, hwc, hcupper, hc⟩ := hclosed
  obtain ⟨wb, hwb, -, hb⟩ := hboundary
  refine ⟨min wc wb, lt_min hwc hwb, (min_le_left wc wb).trans_lt hcupper, ?_⟩
  intro W _ g h
  rcases h with h | h
  · have h' := closedCollapseHypotheses_mono g K A (min_le_left wc wb) h
    exact (hc W g h').imp id fun hG => ⟨h'.1, hG⟩
  · obtain ⟨⟨B⟩, hvol, hder⟩ := boundaryCollapseHypotheses_mono g K A (min_le_right wc wb) h
    obtain ⟨G, -, -⟩ := hb W g B hvol hder
    exact Or.inl ⟨G⟩

end DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation

namespace DifferentialGeometry.Geometry.Collapse

theorem closedCollapseHypotheses_mono_control {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A A' : ℝ → ℝ} {w₀ : ℝ}
    (hAA' : ∀ w, A w ≤ A' w) (h : closedCollapseHypotheses W g K A w₀) :
    closedCollapseHypotheses W g K A' w₀ :=
  ⟨h.1, h.2.1, Curvature.CurvatureRadius.curvatureDerivativesControlled_mono_control hAA' h.2.2⟩

end DifferentialGeometry.Geometry.Collapse
