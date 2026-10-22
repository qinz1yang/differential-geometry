import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainNumerics74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEdpE
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainFc33Row
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdp02RowEDP23
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdp03RowEDP23
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdgeBaseExactApplicationsEDP23
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEZeroDomainsFc35
import DifferentialGeometry.Geometry.Fibration.ActualStageChainFc36Row
import DifferentialGeometry.Geometry.Fibration.ActualStageChainFc37Row
import DifferentialGeometry.Geometry.Fibration.ActualStageChainFc38Row

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedRegisterV4

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}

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

theorem qe_le_thousandth_RNUM (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) :
    R.later.err.co.qe ≤ 1 / 1000 := by
  exact qe_le_thousandth_of_theta_bounds_RNUM
    (R.later.qe_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    R.later.θe_lt_hundredth_VAL6 R.later.θe_pos

theorem b_mul_le_RNUM
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) :
    R.later.split.b * (1000 * R.later.excl.Δ) ≤ 1 := by
  have hlf := hT.complete_caps_V4C.2.1
  have hnum := R.lfr29_numeric_of_below_V4C hlf
  have hb'W := hnum.1.2.1
  have hb := hnum.2.2.2.2
  have hW : lfr29WV4C R.later.excl.Δ R.later.err.bd.τ ≤ 1 / (10 ^ 6 * R.later.excl.Δ) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hb1 : R.later.split.b < 1 / 10 ^ 5 * R.later.err.wk.b' :=
    hb.trans_le (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by norm_num))
  exact b_mul_le_of_scaled_cap_RNUM R.later.Δ_pos_VAL6 hb1 (hb'W.le.trans hW)

theorem beta_two_le_RNUM
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) : R.β 2 ≤ 1 / 10000000 := by
  have hgram := hT.complete_caps_V4C.2.2.1
  have h := (R.gram_request_of_below_V4C hgram).2.2.2
  norm_num at h ⊢
  exact h

theorem gamma_add_beta_lt_RNUM
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) :
    R.later.circle.γ + R.β 2 < 1 / 10 := by
  have hgram := hT.complete_caps_V4C.2.2.1
  have hnum := R.gram_request_of_below_V4C hgram
  have hγ0 := hnum.1
  have hγ1 := hnum.2.1
  have h2 := hnum.2.2.1
  linarith only [hγ0, hγ1, h2]

end ClosedRegisterV4

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz}

theorem edp02_row_RNUM (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    type_of% (S.chain.toGaf02ChainE.edp02_row_EDP23 R.two_le_Δ_EDP23) :=
  S.chain.toGaf02ChainE.edp02_row_EDP23 R.two_le_Δ_EDP23

theorem edp03_row_RNUM (N : ClosedRowsNumericsAt74 S) :
    type_of% (S.chain.toGaf02ChainE.edp03_row_EDP23 R.two_le_Δ_EDP23
      R.stage.c_two_bounds_RGC.2.2.1 (R.chain_scale_small_RGC N.nb_eq N.cw_eq) R.later.ε_pos.le
      (R.eps_lt_RGC N.strategy_below).2 R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le
      R.qe_le_thousandth_RNUM (R.b_mul_le_RNUM N.strategy_below)
      (R.collar_le_RGC N.strategy_below).1 (R.collar_le_RGC N.strategy_below).2.1.le
      (R.collar_le_RGC N.strategy_below).2.2.le) :=
  S.chain.toGaf02ChainE.edp03_row_EDP23 R.two_le_Δ_EDP23
    R.stage.c_two_bounds_RGC.2.2.1 (R.chain_scale_small_RGC N.nb_eq N.cw_eq) R.later.ε_pos.le
    (R.eps_lt_RGC N.strategy_below).2 R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le
    R.qe_le_thousandth_RNUM (R.b_mul_le_RNUM N.strategy_below)
    (R.collar_le_RGC N.strategy_below).1 (R.collar_le_RGC N.strategy_below).2.1.le
    (R.collar_le_RGC N.strategy_below).2.2.le

theorem fc37_row_RNUM (N : ClosedRowsNumericsAt74 S) :
    type_of% (S.chain.fc37_row_FCW R.two_le_Δ_EDP23
      R.stage.c_two_bounds_RGC.2.2.1 (R.chain_scale_small_RGC N.nb_eq N.cw_eq) R.later.ε_pos.le
      (R.eps_lt_RGC N.strategy_below).2 R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le
      R.qe_le_thousandth_RNUM (R.b_mul_le_RNUM N.strategy_below)
      (R.collar_le_RGC N.strategy_below).1 (R.collar_le_RGC N.strategy_below).2.1.le
      (R.collar_le_RGC N.strategy_below).2.2.le) :=
  S.chain.fc37_row_FCW R.two_le_Δ_EDP23
    R.stage.c_two_bounds_RGC.2.2.1 (R.chain_scale_small_RGC N.nb_eq N.cw_eq) R.later.ε_pos.le
    (R.eps_lt_RGC N.strategy_below).2 R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le
    R.qe_le_thousandth_RNUM (R.b_mul_le_RNUM N.strategy_below)
    (R.collar_le_RGC N.strategy_below).1 (R.collar_le_RGC N.strategy_below).2.1.le
    (R.collar_le_RGC N.strategy_below).2.2.le

theorem fc38_row_RNUM (N : ClosedRowsNumericsAt74 S) :
    type_of% (S.chain.fc38_row_FCW (R.beta_two_le_RNUM N.strategy_below)
      (R.gamma_add_beta_lt_RNUM N.strategy_below) N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le) :=
  S.chain.fc38_row_FCW (R.beta_two_le_RNUM N.strategy_below)
    (R.gamma_add_beta_lt_RNUM N.strategy_below) N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le

theorem fc36_row_RNUM (N : ClosedRowsNumericsAt74 S) (hK : 5 ≤ K) :
    type_of% (S.chain.fc36_row_FCW N.eps_lt hK) :=
  S.chain.fc36_row_FCW N.eps_lt hK

theorem fc35_row_RNUM (N : ClosedRowsNumericsAt74 S) :
    ∀ k, type_of% (S.chain.toGaf02ChainE.fc35_row_RWS N.eps_lt N.e_le k) := fun k =>
  S.chain.toGaf02ChainE.fc35_row_RWS N.eps_lt N.e_le k

theorem zsp0405_row_RNUM (N : ClosedRowsNumericsAt74 S) :
    type_of% (S.chain.zsp0405_row_ZSP35 N.eps_lt) :=
  S.chain.zsp0405_row_ZSP35 N.eps_lt

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
