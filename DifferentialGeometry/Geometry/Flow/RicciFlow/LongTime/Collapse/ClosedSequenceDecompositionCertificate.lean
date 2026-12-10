module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainEPbrZ
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SequenceBindings
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem closed_sequence_decomposition_certificate_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2)))
    (hrows : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (V : CompactCarrier.{u})
      (gV : SmoothRiemannianMetric V.model V.Carrier) (M : Boundary.ClosedModel V gV) (δ εr Λz : ℝ),
      (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) →
        Nonempty (Rows V (Geometrization.GraphPresentation.BoundaryTori.empty V))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
          M.gX = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
          (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) ∧
          ∃ Dc : ClosedDecompositionCertificate (Wseq m), Dc.cert.RimProduct ∧
            (Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Wseq m)) ∨
              ((Wseq m).model.boundary (Wseq m).Carrier = ∅ ∧
                ∃ g' : SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier,
                  SectionalBoundedBelow g' 0)) := by
  obtain ⟨T, hTU, hv, hNb, hcw, hreg, hR⟩ := exists_closedStaticRegister_with_rows_source K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, hNb, hcw, hreg, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hM, hne, hS⟩ := ht m hm
  obtain ⟨Rw⟩ := hrows T R (Wseq m) (gseq m) M δ εr Λz hS
  obtain ⟨D⟩ := exists_strongCertificate_of_rows Rw
  have := (hf m).connected
  exact ⟨M, hM, hne, hS, D.toClosed.toClosedCertificate, D.toClosed.rimProduct,
    D.raw_or_aux_nonneg (Wseq m)⟩

theorem eventually_closed_decomposition_certificate_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrows : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (V : CompactCarrier.{u})
      (gV : SmoothRiemannianMetric V.model V.Carrier) (M : Boundary.ClosedModel V gV) (δ εr Λz : ℝ),
      (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) →
        Nonempty (Rows V (Geometrization.GraphPresentation.BoundaryTori.empty V)))
    (W : ℕ → CompactCarrier.{u}) [hW : ∀ m, ConnectedSpace (W m).Carrier]
    (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier)
    (hseq : ∀ m, (∀ p, CurvatureRadius.curvatureRadius (g m) p ≠ ⊤) ∧
      Collapse.closedCollapseHypotheses (W m) (g m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct := by
  obtain ⟨T, -, -, -, -, ⟨R⟩, hR⟩ := closed_sequence_decomposition_certificate_of_rows K hK A hA W g
    (fun m => ⟨(hseq m).2.1, hW m⟩) (fun m => (hseq m).2) hrows
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨R.later.tail, fun m hm => ?_⟩
  obtain ⟨-, -, -, -, Dc, hDc, -⟩ := ht m hm
  exact ⟨Dc, hDc⟩

theorem closed_collapse_graph_or_nonnegative_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrows : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (V : CompactCarrier.{u})
      (gV : SmoothRiemannianMetric V.model V.Carrier) (M : Boundary.ClosedModel V gV) (δ εr Λz : ℝ),
      (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) →
        Nonempty (Rows V (Geometrization.GraphPresentation.BoundaryTori.empty V))) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            SectionalBoundedBelow g' 0) :=
  closed_graph_threshold_of_sequence_binding_rimProduct K A
    (eventually_closed_decomposition_certificate_of_rows K hK A hA hrows)
    exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
