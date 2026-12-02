module

public import DifferentialGeometry.Geometry.Collapse.EdgeCutBaseDomain
public import DifferentialGeometry.Geometry.Collapse.ClosedCutCover
public import DifferentialGeometry.Geometry.Collapse.ClosedZeroDomainExit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.ZeroSublevelEdgePieces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem stage_row_facts (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2) (hK : 5 ≤ K)
    (A : SmoothStageBases S) (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    type_of% (S.chain.zero_slim_edge_pieces A hεr R.two_le_Δ
      (R.edpE_numerics hT hNb hcw).2.2.1 (R.edpE_numerics hT hNb hcw).2.2.2.1
      (R.edpE_numerics hT hNb hcw).2.2.2.2.1 (R.edpE_numerics hT hNb hcw).2.2.2.2.2.1
      R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le R.qe_le_thousandth (R.b_mul_le hT)
      (R.edpE_numerics hT hNb hcw).2.2.2.2.2.2.1
      (R.edpE_numerics hT hNb hcw).2.2.2.2.2.2.2.1
      (R.edpE_numerics hT hNb hcw).2.2.2.2.2.2.2.2
      (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr)
      (S.chain.slimDomains_spec hεr).1 (S.chain.slimDomains_spec hεr).2.1
      (S.chain.slimDomains_spec hεr).2.2.1 (S.goodCut_D₃_reg B hT hεr)
      (S.goodCut_D₃_bdry B hT hεr) hK (S.goodCut_hcpt B hT hεr Htail)) ∧
    CutCoverFacts (S.closedStagesAt B hT hεr A (S.zeroDomainExit hεr)).A
      (S.closedStagesAt B hT hεr A (S.zeroDomainExit hεr)).cut :=
  let hE := R.edpE_numerics hT hNb hcw
  let hSlim := S.chain.slimDomains_spec hεr
  ⟨S.chain.zero_slim_edge_pieces A hεr R.two_le_Δ
      hE.2.2.1 hE.2.2.2.1
      hE.2.2.2.2.1 hE.2.2.2.2.2.1
      R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le R.qe_le_thousandth (R.b_mul_le hT)
      hE.2.2.2.2.2.2.1
      hE.2.2.2.2.2.2.2.1
      hE.2.2.2.2.2.2.2.2
      (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr)
      hSlim.1 hSlim.2.1
      hSlim.2.2.1 (S.goodCut_D₃_reg B hT hεr)
      (S.goodCut_D₃_bdry B hT hεr) hK (S.goodCut_hcpt B hT hεr Htail),
    S.cut_cover_facts B hT hεr A (S.zeroDomainExit hεr)
      (S.goodCut_edgeSet_eq B hT hεr hNb hcw)⟩

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
