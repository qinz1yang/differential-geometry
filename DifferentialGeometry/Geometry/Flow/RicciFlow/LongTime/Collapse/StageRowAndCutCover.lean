module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StageRowFacts
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsNumerics
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimEdgeDecomposition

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

theorem stage_row_and_cut_cover (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (B : ClosedStageBases S) (N : ClosedRowsNumerics S) (hK : 5 ≤ K) (A : SmoothStageBases S)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt)) :
    type_of% (StageChainWithAdjustmentBound.row_complete S.F.family S.chain A
      (R.beta_two_le N.strategy_below) (R.gamma_add_beta_lt N.strategy_below) N.eps_lt
      R.two_le_Δ
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.1
      R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le R.qe_le_thousandth
      (R.b_mul_le N.strategy_below) N.gamma_nonneg N.gamma_le
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.2.2
      (S.chain.slimK₃ N.eps_lt) (S.chain.slimD₃ N.eps_lt)
      (S.chain.slimDomains_spec N.eps_lt).1 (S.chain.slimDomains_spec N.eps_lt).2.1
      (S.chain.slimDomains_spec N.eps_lt).2.2.1
      (S.goodCut_D₃_reg B N.strategy_below N.eps_lt)
      (S.goodCut_D₃_bdry B N.strategy_below N.eps_lt) hK
      (S.goodCut_hcpt B N.strategy_below N.eps_lt Htail)) ∧
    CutCoverFacts (S.closedStagesAt B N.strategy_below N.eps_lt A
        (S.zeroDomainExit N.eps_lt)).A
      (S.closedStagesAt B N.strategy_below N.eps_lt A (S.zeroDomainExit N.eps_lt)).cut :=
  ⟨StageChainWithAdjustmentBound.row_complete S.F.family S.chain A
      (R.beta_two_le N.strategy_below) (R.gamma_add_beta_lt N.strategy_below) N.eps_lt
      R.two_le_Δ
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.1
      R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le R.qe_le_thousandth
      (R.b_mul_le N.strategy_below) N.gamma_nonneg N.gamma_le
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.2.1
      (R.edpE_numerics N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.2.2
      (S.chain.slimK₃ N.eps_lt) (S.chain.slimD₃ N.eps_lt)
      (S.chain.slimDomains_spec N.eps_lt).1 (S.chain.slimDomains_spec N.eps_lt).2.1
      (S.chain.slimDomains_spec N.eps_lt).2.2.1
      (S.goodCut_D₃_reg B N.strategy_below N.eps_lt)
      (S.goodCut_D₃_bdry B N.strategy_below N.eps_lt) hK
      (S.goodCut_hcpt B N.strategy_below N.eps_lt Htail),
    (S.stage_row_facts B N.strategy_below N.nb_eq N.cw_eq N.eps_lt hK A Htail).2⟩

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
