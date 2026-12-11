module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedSequenceDecompositionCertificate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Decomposition.SequenceBindings

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

theorem closed_static_thresholds_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrows : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (V : CompactCarrier.{u})
      (gV : SmoothRiemannianMetric V.model V.Carrier) (M : Boundary.ClosedModel V gV) (δ εr Λz : ℝ),
      (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) →
        Nonempty (Rows V (Geometrization.GraphPresentation.BoundaryTori.empty V)))
    (hbseq : ∃ δStar : ℝ, 0 < δStar ∧
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K (Collapse.boundaryCounterexampleRatio δStar (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio δStar (n + 1)) ∧
          curvatureDerivativesControlled (g n) K A (Collapse.boundaryCounterexampleRatio δStar (n + 1))) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ E : Geometrization.GraphPresentation.BoundaryTori (W n) (B n).count,
          (∃ Dc : DecompositionCertificate (W n) E, Dc.RimProduct) ∧
          ∀ i, Set.range (E.torusMap i) = (B n).component i) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) ∧
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : Collapse.NearlyCuspidalBoundary W g K w₀),
        Collapse.boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) ∧
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        Collapse.staticCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean)) := by
  obtain ⟨δStar, hδ, hseq⟩ := hbseq
  refine ⟨closed_collapse_graph_or_nonnegative_of_rows K hK A hA hrows, ?_,
    Geometrization.GraphManifold.Decomposition.exists_volume_threshold_rawGraphPresentation_or_geometricStructure_of_sequence_bindings K A
      (eventually_closed_decomposition_certificate_of_rows K hK A hA hrows) ⟨δStar, hδ, hseq⟩⟩
  exact boundary_graph_threshold_of_sequence_binding_rimProduct K A hδ hseq
    exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct

theorem closed_collapse_graph_or_geometric_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrows : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (V : CompactCarrier.{u})
      (gV : SmoothRiemannianMetric V.model V.Carrier) (M : Boundary.ClosedModel V gV) (δ εr Λz : ℝ),
      (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) →
        Nonempty (Rows V (Geometrization.GraphPresentation.BoundaryTori.empty V))) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        Collapse.closedCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨w₀, hw₀, hwu, hDI⟩ := closed_collapse_graph_or_nonnegative_of_rows K hK A hA hrows
  exact exists_closed_graph_threshold_disj_of_finite_scales_disj
    ⟨w₀, hw₀, hwu, fun W _ g hfin hcol => finite_scales_disj_of_raw_or_aux_nonneg hDI W g hfin hcol⟩

theorem static_collapse_graph_or_geometric_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x)
    (hrows : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (V : CompactCarrier.{u})
      (gV : SmoothRiemannianMetric V.model V.Carrier) (M : Boundary.ClosedModel V gV) (δ εr Λz : ℝ),
      (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) →
        Nonempty (Rows V (Geometrization.GraphPresentation.BoundaryTori.empty V)))
    (hbseq : ∃ δStar : ℝ, 0 < δStar ∧
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K (Collapse.boundaryCounterexampleRatio δStar (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio δStar (n + 1)) ∧
          curvatureDerivativesControlled (g n) K A (Collapse.boundaryCounterexampleRatio δStar (n + 1))) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ E : Geometrization.GraphPresentation.BoundaryTori (W n) (B n).count,
          (∃ Dc : DecompositionCertificate (W n) E, Dc.RimProduct) ∧
          ∀ i, Set.range (E.torusMap i) = (B n).component i) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        Collapse.staticCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  (closed_static_thresholds_of_rows K hK A hA hrows hbseq).2.2

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
