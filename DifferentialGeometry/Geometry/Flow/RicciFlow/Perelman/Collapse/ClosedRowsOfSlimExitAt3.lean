module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSaturation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitChoiceWithFreeEnds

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

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
  (A : SmoothStageBases S) (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))

theorem closed_rows_of_slim_exit_three (hK : 5 ≤ K)
    (faces : JunctionFaceExitWithCharts (S.stagesAtZ B hT hεr A)
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK))
      (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
      (S.finalExitAtZ B hT hNb hcw hεr A Htail
        (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw)))
    (rims : JunctionRimFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut
      ((S.stagesAtZ B hT hεr A).rows
        (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
          (S.slimExitAt3 B hT hεr A hK))
        (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
        (S.finalExitAtZ B hT hNb hcw hεr A Htail
          (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw))))
    (hdesc : ∀ e, CornerDescent faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  S.closed_rows_of_face_descent_and_junction_rims B hT hNb hcw hεr A Htail (S.slimExitAt3 B hT hεr A hK)
    (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw) faces rims
    hdesc hrank

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
