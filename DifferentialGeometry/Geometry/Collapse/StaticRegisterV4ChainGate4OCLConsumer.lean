import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainGate4OCL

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

theorem exitsAtZ_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C) (hεr : εr < 1 / 2)
    (A : SmoothStageBases74 S) (Htail : ClosedFdcFacts74 (S.goodCut_OCL B hT hεr)) :
    (⋃ i, range ((S.zsp02SmoothExit74 hεr).rows.piece i).map = M.ψ '' S.chain.zeroUnion_ZSP35) ∧
      Nonempty (EDP04WholeDiskExitU74 (S.stagesAtZ_OCL B hT hεr A)) ∧
      ((S.stagesAtZ_OCL B hT hεr A).cut.M₃ = (S.stagesAtZ_OCL B hT hεr A).cut.circleRegion →
        Nonempty (FDC03ActualRemainderU74 (S.stagesAtZ_OCL B hT hεr A))) :=
  ⟨S.zeroRanges_at_OCL (S.zsp02SmoothExit74 hεr),
    ⟨S.edgeExitAtZ_OCL B hT hNb hcw hεr A Htail⟩,
    fun hsat => ⟨S.finalExitAtZ_OCL B hT hNb hcw hεr A Htail hsat⟩⟩

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
