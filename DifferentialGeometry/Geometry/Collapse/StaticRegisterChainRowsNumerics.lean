module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsE
public import DifferentialGeometry.Geometry.Collapse.ClosedChainRowsGeometry
public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainZeroDomainExtraction
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeBaseTotal
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeHeightProperties
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeDiskBundleSublevel
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleRemainderFibreConstancy
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedStaticRegister

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}

theorem beta_two_le
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (R : ClosedStaticRegister (earlyDataShared K) T) : R.β 2 ≤ 1 / 10000000 := by
  have hgram := hT.complete_caps.2.2.1
  have h := (R.gram_request_of_below hgram).2.2.2
  norm_num at h ⊢
  exact h

theorem gamma_add_beta_lt
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.later.circle.γ + R.β 2 < 1 / 10 := by
  have hgram := hT.complete_caps.2.2.1
  have hnum := R.gram_request_of_below hgram
  have hγ0 := hnum.1
  have hγ1 := hnum.2.1
  have h2 := hnum.2.2.1
  linarith only [hγ0, hγ1, h2]

end ClosedStaticRegister

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainOrientedRowsSource K R M δ εr Λz}

theorem edge_row (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    type_of% (S.chain.toStageChainWithPlanes.row R.two_le_Δ) :=
  S.chain.toStageChainWithPlanes.row R.two_le_Δ

theorem edge_height_row (N : ClosedRowsNumerics R εr) :
    type_of% (S.chain.toStageChainWithPlanes.edge_height_row R.two_le_Δ
      R.stage.c_two_bounds.2.2.1 (R.chain_scale_small N.nb_eq N.cw_eq) R.later.ε_pos.le
      (R.eps_lt N.strategy_below).2 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
      R.qe_le_thousandth (R.b_mul_le N.strategy_below)
      (R.collar_le N.strategy_below).1 (R.collar_le N.strategy_below).2.1.le
      (R.collar_le N.strategy_below).2.2.le) :=
  S.chain.toStageChainWithPlanes.edge_height_row R.two_le_Δ
    R.stage.c_two_bounds.2.2.1 (R.chain_scale_small N.nb_eq N.cw_eq) R.later.ε_pos.le
    (R.eps_lt N.strategy_below).2 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth (R.b_mul_le N.strategy_below)
    (R.collar_le N.strategy_below).1 (R.collar_le N.strategy_below).2.1.le
    (R.collar_le N.strategy_below).2.2.le

theorem edge_disk_bundle_partial_row (N : ClosedRowsNumerics R εr) :
    type_of% (S.chain.edge_disk_bundle_partial_row R.two_le_Δ
      R.stage.c_two_bounds.2.2.1 (R.chain_scale_small N.nb_eq N.cw_eq) R.later.ε_pos.le
      (R.eps_lt N.strategy_below).2 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
      R.qe_le_thousandth (R.b_mul_le N.strategy_below)
      (R.collar_le N.strategy_below).1 (R.collar_le N.strategy_below).2.1.le
      (R.collar_le N.strategy_below).2.2.le) :=
  S.chain.edge_disk_bundle_partial_row R.two_le_Δ
    R.stage.c_two_bounds.2.2.1 (R.chain_scale_small N.nb_eq N.cw_eq) R.later.ε_pos.le
    (R.eps_lt N.strategy_below).2 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth (R.b_mul_le N.strategy_below)
    (R.collar_le N.strategy_below).1 (R.collar_le N.strategy_below).2.1.le
    (R.collar_le N.strategy_below).2.2.le

theorem circle_remainder_partial_row (N : ClosedRowsNumerics R εr) :
    type_of% (S.chain.circle_remainder_partial_row (R.beta_two_le N.strategy_below)
      (R.gamma_add_beta_lt N.strategy_below) N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le) :=
  S.chain.circle_remainder_partial_row (R.beta_two_le N.strategy_below)
    (R.gamma_add_beta_lt N.strategy_below) N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le

theorem zeroDomain_extraction (N : ClosedRowsNumerics R εr) :
    ∀ k, type_of% (S.chain.toStageChainWithPlanes.zeroDomain_extraction N.eps_lt N.e_le k) := fun k =>
  S.chain.toStageChainWithPlanes.zeroDomain_extraction N.eps_lt N.e_le k

theorem exists_slimPiece_decomposition (N : ClosedRowsNumerics R εr) :
    type_of% (S.chain.exists_slim_piece_decomposition N.eps_lt) :=
  S.chain.exists_slim_piece_decomposition N.eps_lt

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
