module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdpE
public import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
public import DifferentialGeometry.Geometry.Fibration.StageChainZeroDomainExtraction
public import DifferentialGeometry.Geometry.Fibration.EdgeBaseTotal
public import DifferentialGeometry.Geometry.Fibration.EdgeHeightProperties
public import DifferentialGeometry.Geometry.Fibration.EdgeDiskBundleSublevel
public import DifferentialGeometry.Geometry.Fibration.CircleRemainderFibreConstancy

@[expose] public section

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

private lemma qe_le_thousandth_of_theta_bounds_RNUM {q θ : ℝ}
    (hq : q < θ ^ 2 / 10 ^ 8) (hθ : θ < 1 / 100) (hθ0 : 0 < θ) :
    q ≤ 1 / 1000 := by
  have hsq : θ ^ 2 / 10 ^ 8 ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith only [hθ, hθ0]
  exact hq.le.trans hsq

private lemma b_mul_le_of_scaled_cap_RNUM {b b' Δ : ℝ}
    (hΔ : 0 < Δ) (hb : b < 1 / 10 ^ 5 * b')
    (hb' : b' ≤ 1 / (10 ^ 6 * Δ)) : b * (1000 * Δ) ≤ 1 := by
  have hb2 : b < 1 / 10 ^ 5 * (1 / (10 ^ 6 * Δ)) :=
    hb.trans_le (mul_le_mul_of_nonneg_left hb' (by norm_num))
  have e : 1 / 10 ^ 5 * (1 / (10 ^ 6 * Δ)) * (1000 * Δ) = 1 / 10 ^ 8 := by
    field_simp [ne_of_gt hΔ]
    norm_num
  have h := mul_lt_mul_of_pos_right hb2 (by positivity : 0 < 1000 * Δ)
  rw [e] at h
  exact h.le.trans (by norm_num)

theorem qe_le_thousandth_RNUM (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.later.err.co.qe ≤ 1 / 1000 := by
  exact qe_le_thousandth_of_theta_bounds_RNUM
    (R.later.qe_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    R.later.θe_lt_hundredth R.later.θe_pos

theorem b_mul_le_RNUM
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.later.split.b * (1000 * R.later.excl.Δ) ≤ 1 := by
  have hlf := hT.complete_caps.2.1
  have hnum := R.numeric_of_below hlf
  have hb'W := hnum.1.2.1
  have hb := hnum.2.2.2.2
  have hW : coarseBorderBound R.later.excl.Δ R.later.err.bd.τ ≤ 1 / (10 ^ 6 * R.later.excl.Δ) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hb1 : R.later.split.b < 1 / 10 ^ 5 * R.later.err.wk.b' :=
    hb.trans_le (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by norm_num))
  exact b_mul_le_of_scaled_cap_RNUM R.later.Δ_pos hb1 (hb'W.le.trans hW)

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
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainOrientedRowsSource K R M δ εr Λz}

theorem edge_row (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    type_of% (S.chain.toStageChainWithPlanes.row R.two_le_Δ) :=
  S.chain.toStageChainWithPlanes.row R.two_le_Δ

theorem edge_height_row (N : ClosedRowsNumerics S) :
    type_of% (S.chain.toStageChainWithPlanes.edge_height_row R.two_le_Δ
      R.stage.c_two_bounds.2.2.1 (R.chain_scale_small N.nb_eq N.cw_eq) R.later.ε_pos.le
      (R.eps_lt N.strategy_below).2 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
      R.qe_le_thousandth_RNUM (R.b_mul_le_RNUM N.strategy_below)
      (R.collar_le N.strategy_below).1 (R.collar_le N.strategy_below).2.1.le
      (R.collar_le N.strategy_below).2.2.le) :=
  S.chain.toStageChainWithPlanes.edge_height_row R.two_le_Δ
    R.stage.c_two_bounds.2.2.1 (R.chain_scale_small N.nb_eq N.cw_eq) R.later.ε_pos.le
    (R.eps_lt N.strategy_below).2 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth_RNUM (R.b_mul_le_RNUM N.strategy_below)
    (R.collar_le N.strategy_below).1 (R.collar_le N.strategy_below).2.1.le
    (R.collar_le N.strategy_below).2.2.le

theorem edge_disk_bundle_partial_row (N : ClosedRowsNumerics S) :
    type_of% (S.chain.edge_disk_bundle_partial_row R.two_le_Δ
      R.stage.c_two_bounds.2.2.1 (R.chain_scale_small N.nb_eq N.cw_eq) R.later.ε_pos.le
      (R.eps_lt N.strategy_below).2 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
      R.qe_le_thousandth_RNUM (R.b_mul_le_RNUM N.strategy_below)
      (R.collar_le N.strategy_below).1 (R.collar_le N.strategy_below).2.1.le
      (R.collar_le N.strategy_below).2.2.le) :=
  S.chain.edge_disk_bundle_partial_row R.two_le_Δ
    R.stage.c_two_bounds.2.2.1 (R.chain_scale_small N.nb_eq N.cw_eq) R.later.ε_pos.le
    (R.eps_lt N.strategy_below).2 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth_RNUM (R.b_mul_le_RNUM N.strategy_below)
    (R.collar_le N.strategy_below).1 (R.collar_le N.strategy_below).2.1.le
    (R.collar_le N.strategy_below).2.2.le

theorem circle_remainder_partial_row (N : ClosedRowsNumerics S) :
    type_of% (S.chain.circle_remainder_partial_row (R.beta_two_le N.strategy_below)
      (R.gamma_add_beta_lt N.strategy_below) N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le) :=
  S.chain.circle_remainder_partial_row (R.beta_two_le N.strategy_below)
    (R.gamma_add_beta_lt N.strategy_below) N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le

theorem zeroDomain_extraction (N : ClosedRowsNumerics S) :
    ∀ k, type_of% (S.chain.toStageChainWithPlanes.zeroDomain_extraction N.eps_lt N.e_le k) := fun k =>
  S.chain.toStageChainWithPlanes.zeroDomain_extraction N.eps_lt N.e_le k

theorem exists_slimPiece_decomposition (N : ClosedRowsNumerics S) :
    type_of% (S.chain.exists_slim_piece_decomposition N.eps_lt) :=
  S.chain.exists_slim_piece_decomposition N.eps_lt

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
