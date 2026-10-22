import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCircleTrivAtOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCoverAtOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem exists_fdc03RemainderAt_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)
    (Htail : ClosedFdcFacts74 (S.goodCut_OCL B hT hεr))
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (hsat : (S.closedStagesAt_OCL B hT hεr A zero).cut.M₃ =
      (S.closedStagesAt_OCL B hT hεr A zero).cut.circleRegion) :
    Nonempty (FDC03ActualRemainderU74 (S.closedStagesAt_OCL B hT hεr A zero)) :=
  ⟨S.fdc03RemainderAt_OCL B hT hεr A zero edge
    (S.circleCutFactsAt2_OCL B hT hεr A zero Htail hsat)⟩

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
