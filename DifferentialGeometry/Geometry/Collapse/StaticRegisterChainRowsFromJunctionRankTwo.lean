module

public import DifferentialGeometry.Geometry.Collapse.EdgeCutBaseDomain
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionEdge

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem closed_rows_of_junction_edge (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
    (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (X : SlimExit (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (rank_two : ∀ x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource,
      (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x =
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
        (mfderiv W.model (𝓡 1) ((S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
            (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) x v,
          mfderiv W.model 𝓘(ℝ, ℝ) (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x v))
    (cf : CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.slimCutExit B hT hεr A zero X)
      (S.edgeExitAt2 B hT hNb hcw hεr A zero
        (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two))
      (S.circleCutExitOfFacts B hT hεr A zero
        (S.edgeExitAt2 B hT hNb hcw hεr A zero
          (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two)) cf))
    (rims : JunctionRimFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut
      ((S.closedStagesAt B hT hεr A zero).rows (S.slimCutExit B hT hεr A zero X)
        (S.edgeExitAt2 B hT hNb hcw hεr A zero
          (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two))
        (S.circleCutExitOfFacts B hT hεr A zero
          (S.edgeExitAt2 B hT hNb hcw hεr A zero
            (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two)) cf)))
    (hdesc : ∀ e, CornerDescent faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  S.closed_rows_of_cut_facts_and_junction_rims B hT hNb hcw hεr A zero X
    (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two)
    cf faces rims hdesc hrank

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
