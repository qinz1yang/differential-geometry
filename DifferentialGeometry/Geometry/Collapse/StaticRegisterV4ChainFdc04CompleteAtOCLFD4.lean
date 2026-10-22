import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainFdc04AtOCLFD4
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsNumerics74
import DifferentialGeometry.Geometry.Fibration.ActualStageChainFdc04CompleteFD4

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

theorem fdc04_row_complete_at_OCL_FD4 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S) (N : ClosedRowsNumericsAt74 S) (hK : 5 ≤ K) (A : SmoothStageBases74 S)
    (Htail : ClosedFdcFacts74 (S.goodCut_OCL B N.strategy_below N.eps_lt)) :
    type_of% (Gaf02ChainEJA.fdc04_row_complete_FD4 S.F.family S.chain A
      (R.beta_two_le_RNUM N.strategy_below) (R.gamma_add_beta_lt_RNUM N.strategy_below) N.eps_lt
      R.two_le_Δ_EDP23
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.1
      R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le R.qe_le_thousandth_OCL
      (R.b_mul_le_OCL N.strategy_below) N.gamma_nonneg N.gamma_le
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.2.2
      (S.chain.slimK₃_OCL N.eps_lt) (S.chain.slimD₃_OCL N.eps_lt)
      (S.chain.slimDomains_spec_OCL N.eps_lt).1 (S.chain.slimDomains_spec_OCL N.eps_lt).2.1
      (S.chain.slimDomains_spec_OCL N.eps_lt).2.2.1
      (S.goodCut_D₃_reg_OCL B N.strategy_below N.eps_lt)
      (S.goodCut_D₃_bdry_OCL B N.strategy_below N.eps_lt) hK
      (S.goodCut_hcpt_OCL B N.strategy_below N.eps_lt Htail)) ∧
    CutCoverFacts74 (S.closedStagesAt_OCL B N.strategy_below N.eps_lt A
        (S.zsp02SmoothExit74 N.eps_lt)).A
      (S.closedStagesAt_OCL B N.strategy_below N.eps_lt A (S.zsp02SmoothExit74 N.eps_lt)).cut :=
  ⟨Gaf02ChainEJA.fdc04_row_complete_FD4 S.F.family S.chain A
      (R.beta_two_le_RNUM N.strategy_below) (R.gamma_add_beta_lt_RNUM N.strategy_below) N.eps_lt
      R.two_le_Δ_EDP23
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.1
      R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le R.qe_le_thousandth_OCL
      (R.b_mul_le_OCL N.strategy_below) N.gamma_nonneg N.gamma_le
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.2.1
      (R.edpE_numerics_RGC N.strategy_below N.nb_eq N.cw_eq).2.2.2.2.2.2.2.2
      (S.chain.slimK₃_OCL N.eps_lt) (S.chain.slimD₃_OCL N.eps_lt)
      (S.chain.slimDomains_spec_OCL N.eps_lt).1 (S.chain.slimDomains_spec_OCL N.eps_lt).2.1
      (S.chain.slimDomains_spec_OCL N.eps_lt).2.2.1
      (S.goodCut_D₃_reg_OCL B N.strategy_below N.eps_lt)
      (S.goodCut_D₃_bdry_OCL B N.strategy_below N.eps_lt) hK
      (S.goodCut_hcpt_OCL B N.strategy_below N.eps_lt Htail),
    (S.fdc04_row_at_OCL_FD4 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt hK A Htail).2⟩

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
