import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCbaseDomainOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGate2OCL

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

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem closed_rows_gate3 (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
    (A : SmoothStageBases74 S) (zero : ZeroDomainExit S)
    (Htail : ClosedFdcFacts74 (S.goodCut B hT hεr))
    (X : SlimExit74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (rank_two : ∀ x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource,
      (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x =
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
        (mfderiv W.model (𝓡 1) ((S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
            (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) x v,
          mfderiv W.model 𝓘(ℝ, ℝ) (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x v))
    (cf : CircleCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.zsp04ExitAt B hT hεr A zero X)
      (S.edgeExitAt2 B hT hNb hcw hεr A zero
        (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two))
      (S.fdc03RemainderAt B hT hεr A zero
        (S.edgeExitAt2 B hT hNb hcw hεr A zero
          (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two)) cf))
    (rims : JunctionRimFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut
      ((S.closedStagesAt B hT hεr A zero).rows (S.zsp04ExitAt B hT hεr A zero X)
        (S.edgeExitAt2 B hT hNb hcw hεr A zero
          (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two))
        (S.fdc03RemainderAt B hT hεr A zero
          (S.edgeExitAt2 B hT hNb hcw hεr A zero
            (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two)) cf)))
    (hdesc : ∀ e, CornerDescent74 faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank74 faces.facts rims e, Nonempty (CornerDescended74 K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  S.closed_rows_gate2 B hT hNb hcw hεr A zero X
    (S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail rank_two)
    cf faces rims hdesc hrank

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
