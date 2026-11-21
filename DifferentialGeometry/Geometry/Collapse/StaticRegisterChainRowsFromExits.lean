module

public import DifferentialGeometry.Geometry.Collapse.ClosedCutCover
public import DifferentialGeometry.Geometry.Collapse.ClosedStageExits
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsAtGoodCut
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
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
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem remaining_row_exits_of_slim_exit
    (X : SlimExit (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (cf : CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.slimCutExit B hT hεr A zero X) edge (S.circleCutExitOfFacts B hT hεr A zero edge cf))
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.slimCutExit B hT hεr A zero X) edge (S.circleCutExitOfFacts B hT hεr A zero edge cf)
      faces) :
    RemainingRowExits S B (S.goodCut B hT hεr) :=
  S.remaining_row_exits_of_stage_exits B hT hεr A zero
    (S.slimCutExit B hT hεr A zero X) edge
    (S.circleCutExitOfFacts B hT hεr A zero edge cf) faces rims

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
