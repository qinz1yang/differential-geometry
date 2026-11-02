import DifferentialGeometry.Geometry.Collapse.ClosedStaticThresholdsOfRows
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem closed_collapse_graph_or_geometric_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrows : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (V : CompactCarrier.{u})
      (gV : SmoothRiemannianMetric V.model V.Carrier) (M : ClosedModel V gV) (δ εr Λz : ℝ),
      (∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) →
        Nonempty (Rows V (BoundaryTori.empty V))) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        closedCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨w₀, hw₀, hwu, hDI⟩ := closed_collapse_graph_or_nonnegative_of_rows K hK A hA hrows
  exact exists_closed_graph_threshold_disj_of_finite_scales_disj
    ⟨w₀, hw₀, hwu, fun W _ g hfin hcol => finite_scales_disj_of_raw_or_aux_nonneg hDI W g hfin hcol⟩

theorem static_collapse_graph_or_geometric_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x)
    (hrows : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (V : CompactCarrier.{u})
      (gV : SmoothRiemannianMetric V.model V.Carrier) (M : ClosedModel V gV) (δ εr Λz : ℝ),
      (∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) →
        Nonempty (Rows V (BoundaryTori.empty V)))
    (hbseq : ∃ δStar : ℝ, 0 < δStar ∧
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
          curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1))) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ E : BoundaryTori (W n) (B n).count,
          (∃ Dc : DecompositionCertificate (W n) E, Dc.RimProduct) ∧
          ∀ i, Set.range (E.torusMap i) = (B n).component i) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        staticCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  (closed_static_thresholds_of_rows K hK A hA hrows hbseq).2.2

end DifferentialGeometry.Geometry.Collapse
