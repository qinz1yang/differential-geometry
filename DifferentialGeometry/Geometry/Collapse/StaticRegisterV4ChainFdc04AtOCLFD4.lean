import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEdgeSetEqOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCbaseDomainOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainZeroExit74
import DifferentialGeometry.Geometry.Fibration.ActualStageChainFdc04RowFD4

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem fdc04_row_at_OCL_FD4 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C) (hεr : εr < 1 / 2) (hK : 5 ≤ K)
    (A : SmoothStageBases74 S) (Htail : ClosedFdcFacts74 (S.goodCut_OCL B hT hεr)) :
    type_of% (S.chain.fdc04_row_FD4 A hεr R.two_le_Δ_EDP23
      (R.edpE_numerics_RGC hT hNb hcw).2.2.1 (R.edpE_numerics_RGC hT hNb hcw).2.2.2.1
      (R.edpE_numerics_RGC hT hNb hcw).2.2.2.2.1 (R.edpE_numerics_RGC hT hNb hcw).2.2.2.2.2.1
      R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le R.qe_le_thousandth_OCL (R.b_mul_le_OCL hT)
      (R.edpE_numerics_RGC hT hNb hcw).2.2.2.2.2.2.1
      (R.edpE_numerics_RGC hT hNb hcw).2.2.2.2.2.2.2.1
      (R.edpE_numerics_RGC hT hNb hcw).2.2.2.2.2.2.2.2
      (S.chain.slimK₃_OCL hεr) (S.chain.slimD₃_OCL hεr)
      (S.chain.slimDomains_spec_OCL hεr).1 (S.chain.slimDomains_spec_OCL hεr).2.1
      (S.chain.slimDomains_spec_OCL hεr).2.2.1 (S.goodCut_D₃_reg_OCL B hT hεr)
      (S.goodCut_D₃_bdry_OCL B hT hεr) hK (S.goodCut_hcpt_OCL B hT hεr Htail)) ∧
    CutCoverFacts74 (S.closedStagesAt_OCL B hT hεr A (S.zsp02SmoothExit74 hεr)).A
      (S.closedStagesAt_OCL B hT hεr A (S.zsp02SmoothExit74 hεr)).cut :=
  let hE := R.edpE_numerics_RGC hT hNb hcw
  let hSlim := S.chain.slimDomains_spec_OCL hεr
  ⟨S.chain.fdc04_row_FD4 A hεr R.two_le_Δ_EDP23
      hE.2.2.1 hE.2.2.2.1
      hE.2.2.2.2.1 hE.2.2.2.2.2.1
      R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le R.qe_le_thousandth_OCL (R.b_mul_le_OCL hT)
      hE.2.2.2.2.2.2.1
      hE.2.2.2.2.2.2.2.1
      hE.2.2.2.2.2.2.2.2
      (S.chain.slimK₃_OCL hεr) (S.chain.slimD₃_OCL hεr)
      hSlim.1 hSlim.2.1
      hSlim.2.2.1 (S.goodCut_D₃_reg_OCL B hT hεr)
      (S.goodCut_D₃_bdry_OCL B hT hεr) hK (S.goodCut_hcpt_OCL B hT hεr Htail),
    S.cover_at_OCL B hT hεr A (S.zsp02SmoothExit74 hεr)
      (S.goodCut_edgeSet_eq_OCL B hT hεr hNb hcw)⟩

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
