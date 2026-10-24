import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowsStrategy

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

universe u

def partialRowsScaleStrategyV2 (D : ClosedEarlyData) : ClosedThresholdsV2 D :=
  { partialRowsStrategy D with
    ΔLow := fun _ ci _ _ => 504000 * (4000 / ci.γc) ^ 2
    errorsUp := fun st ci ex => min ((partialRowsStrategy D).errorsUp st ci ex)
      (posOr (ci.γc / 8000))
    errorsUp_pos := fun st ci ex =>
      lt_min ((partialRowsStrategy D).errorsUp_pos st ci ex) (posOr_pos _)
    sectionUp := fun st ci ex co => min ((partialRowsStrategy D).sectionUp st ci ex co)
      (posOr ((ci.γc / 4000) ^ 2 / 3780))
    sectionUp_pos := fun st ci ex co =>
      lt_min ((partialRowsStrategy D).sectionUp_pos st ci ex co) (posOr_pos _)
    scaleUp := fun _ ci ex _ => min 1 (posOr (ci.γc / (1200000 * ex.Δ)))
    scaleUp_pos := fun _ _ _ _ => lt_min one_pos (posOr_pos _) }

theorem ClosedStrategyRefines.rows_VAL4 {D : ClosedEarlyData} {T : ClosedThresholdsV2 D}
    (h : ClosedStrategyRefines T (partialRowsScaleStrategyV2 D)) :
    ClosedStrategyRefines T (partialRowsStrategy D) where
  Nb_eq := h.Nb_eq
  cw_eq := h.cw_eq
  I₁_eq := h.I₁_eq
  LmaxLow_eq := h.LmaxLow_eq
  endpointUp_eq := h.endpointUp_eq
  circleUp_le := h.circleUp_le
  lc18_le := h.lc18_le
  β₂Up_le := h.β₂Up_le
  ΔLow_ge := fun st ci β₃ β₂ =>
    (mul_nonneg (by norm_num) (sq_nonneg (4000 / ci.γc))).trans (h.ΔLow_ge st ci β₃ β₂)
  errorsUp_le := fun st ci ex => (h.errorsUp_le st ci ex).trans (min_le_left _ _)
  sectionUp_le := fun st ci ex co => (h.sectionUp_le st ci ex co).trans (min_le_left _ _)
  lfr29W_le := h.lfr29W_le
  σcolUp_le := h.σcolUp_le
  scaleUp_le := fun st ci ex er => (h.scaleUp_le st ci ex er).trans (min_le_left _ _)
  wUp_le := h.wUp_le
  splitUp_le := h.splitUp_le
  β₁Up_le := h.β₁Up_le
  T₀Low_ge := h.T₀Low_ge
  tailLow_ge := h.tailLow_ge

theorem closedScaleBudgetV2_of_refines_VAL4 {D : ClosedEarlyData} {T : ClosedThresholdsV2 D}
    (hTU : ClosedStrategyRefines T (partialRowsScaleStrategyV2 D)) (R : ClosedRegisterV2 D T) :
    ClosedScaleBudget R := by
  have hΔ0 : 0 < R.later.excl.Δ := R.later.Δ_pos
  have hγc0 : 0 < R.later.circle.γc := R.later.γc_pos
  have hτ0 : 0 < R.later.err.bd.τ := R.later.τ_pos
  have hεU := R.later.ε_lt.trans_le ((hTU.errorsUp_le _ _ _).trans (min_le_right _ _))
  have hε : R.later.err.co.ε < R.later.circle.γc / 8000 :=
    hεU.trans_eq (posOr_eq (by positivity))
  have hroot : 504000 * (4000 / R.later.circle.γc) ^ 2 < R.later.excl.Δ :=
    ((hTU.ΔLow_ge _ _ _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      R.later.Δ_gt
  have hΛU := R.later.Λ_lt.trans_le ((hTU.scaleUp_le _ _ _ _).trans (min_le_right _ _))
  have hΛ : R.later.scale.Λ < R.later.circle.γc / (1200000 * R.later.excl.Δ) :=
    hΛU.trans_eq (posOr_eq (by positivity))
  have hτU := (R.later.τ_lt.trans_le (min_le_right _ _)).trans_le
    ((hTU.sectionUp_le _ _ _ _).trans (min_le_right _ _))
  have hτ : R.later.err.bd.τ < (R.later.circle.γc / 4000) ^ 2 / 3780 :=
    hτU.trans_eq (posOr_eq (by positivity))
  have hL := R.later.regScale_L
  unfold closedLongLength at hL
  have h2 := R.later.regScale_two
  have h100 := R.later.regScale_100
  refine ⟨by linarith only [h2], ?_, (h100.trans (by norm_num)).le,
    c14_staged_budget hγc0 hε hroot hΛ hτ0.le hτ,
    R.later.lfr29_Λ.trans_eq (by norm_num), h100.le⟩
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hL]

end DifferentialGeometry.Geometry.Collapse
