import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterV2
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV2Realization
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV2RowsStrategy

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

structure PartialBoundaryThresholdValidityV2_BQ (K : ℕ) (D : BoundaryEarlyData)
    (T : BoundaryThresholdsV2 D) : Prop where
  N_ge : gafMultiplicity ≤ D.N
  P_ge : cgpProfileBound ≤ D.P
  P_ge_sgp : sgpProfileBound ≤ D.P
  P_ge_zero : zeroProfileBound ≤ D.P
  L₀_ge : gafDerivativeBound ≤ D.L₀
  Ξ_cfs15 : ∀ j, Cfs15ModulusOut (gafStageDim j) K (5 / 3) (D.Ξ j)
  Ξ_range : ∀ (st : ClosedStage D.toClosedEarlyData) j,
    Cfs15ModulusAtV2 (gafStageDim j) K (5 / 3) (D.Ξ j) (st.Γ j)
  lc18_le : ∀ ϑ sh bc, (T.interior ϑ sh bc).lc18 ≤ threeSplittingExclusionThreshold.{0, 0}
  I₁_eq : ∀ ϑ sh bc, (T.interior ϑ sh bc).I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2

structure BoundaryStrategyRefinesV2_BQ {D : BoundaryEarlyData} (T U : BoundaryThresholdsV2 D) :
    Prop where
  ϑUp_le : ∀ st, T.ϑUp st ≤ U.ϑUp st
  shortUp_le : ∀ st ϑ, T.shortUp st ϑ ≤ U.shortUp st ϑ
  bcgUp_le : ∀ st ϑ, T.bcgUp st ϑ ≤ U.bcgUp st ϑ
  interior_refines : ∀ ϑ sh bc, ClosedStrategyRefinesV2 (T.interior ϑ sh bc) (U.interior ϑ sh bc)
  cuspUp_le : ∀ st ϑ sh bc v, T.cuspUp st ϑ sh bc v ≤ U.cuspUp st ϑ sh bc v
  cuspRadii_ge : ∀ st ϑ sh bc v q, U.cuspRadii st ϑ sh bc v q ≤ T.cuspRadii st ϑ sh bc v q
  productUp_le : ∀ st ϑ sh bc v q H, T.productUp st ϑ sh bc v q H ≤ U.productUp st ϑ sh bc v q H
  tailLow_ge : ∀ st ϑ sh bc v q H r, U.tailLow st ϑ sh bc v q H r ≤ T.tailLow st ϑ sh bc v q H r
  fixed_subset : U.fixedConstants ⊆ T.fixedConstants

namespace PartialBoundaryThresholdValidityV2_BQ

variable {K : ℕ} {D : BoundaryEarlyData} {T : BoundaryThresholdsV2 D}

theorem β₃_le_BQ (hv : PartialBoundaryThresholdValidityV2_BQ K D T) (R : BoundaryRegisterV2 D T) :
    R.later.excl.β₃ ≤ threeSplittingExclusionThreshold.{0, 0} :=
  (R.later.β₃_lt.trans_le (hv.lc18_le R.ϑ R.shortErr R.bcgErr)).le

theorem toClosed_lc18_I₁_BQ (hv : PartialBoundaryThresholdValidityV2_BQ K D T)
    (ϑ : Fin 3 → ℝ) (sh bc : ℝ) :
    (T.toClosed ϑ sh bc).lc18 ≤ threeSplittingExclusionThreshold.{0, 0} ∧
      (T.toClosed ϑ sh bc).I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 :=
  ⟨hv.lc18_le ϑ sh bc, hv.I₁_eq ϑ sh bc⟩

end PartialBoundaryThresholdValidityV2_BQ

namespace BoundaryStrategyRefinesV2_BQ

variable {D : BoundaryEarlyData} {T U : BoundaryThresholdsV2 D}

theorem ϑ_lt_BQ (h : BoundaryStrategyRefinesV2_BQ T U) (R : BoundaryRegisterV2 D T) (j : Fin 3) :
    R.ϑ j < U.ϑUp R.stage :=
  ((R.ϑ_lt j).trans_le (min_le_right _ _)).trans_le (h.ϑUp_le R.stage)

theorem tailLow_le_BQ (h : BoundaryStrategyRefinesV2_BQ T U) (R : BoundaryRegisterV2 D T) :
    U.tailLow R.stage R.ϑ R.shortErr R.bcgErr R.later.values R.cuspQuality R.cuspRadius
      R.physicalScale ≤ R.tail :=
  (h.tailLow_ge _ _ _ _ _ _ _ _).trans R.tail_ge

theorem cuspQuality_lt_BQ (h : BoundaryStrategyRefinesV2_BQ T U) (R : BoundaryRegisterV2 D T) :
    R.cuspQuality < U.cuspUp R.stage R.ϑ R.shortErr R.bcgErr R.later.values :=
  (R.cuspQuality_lt.trans_le (min_le_left _ _)).trans_le (h.cuspUp_le _ _ _ _ _)

end BoundaryStrategyRefinesV2_BQ

theorem integral_sinh_sq_pos_BQ : 0 < ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (f := fun t : ℝ => Real.sinh t ^ 2)
    ((Real.continuous_sinh.pow 2).intervalIntegrable 0 1)
    (fun x hx => pow_pos (Real.sinh_pos_iff.mpr hx.1) 2) one_pos

def boundaryEarlyDataV3_BQ (K : ℕ) : BoundaryEarlyData :=
  { closedEarlyDataV3 K with δStar := 1, δStar_pos := one_pos, C₀ := 1, C₀_pos := one_pos }

def boundaryThresholdsV3_BQ (K : ℕ) : BoundaryThresholdsV2 (boundaryEarlyDataV3_BQ K) where
  ϑUp := fun _ => 1
  ϑUp_pos := fun _ => one_pos
  shortUp := fun _ _ => 1
  shortUp_pos := fun _ _ => one_pos
  bcgUp := fun _ _ => 1
  bcgUp_pos := fun _ _ => one_pos
  interior := fun _ _ _ =>
    { partialRowsStrategyV2 (boundaryEarlyDataV3_BQ K).toClosedEarlyData with
      lc18 := threeSplittingExclusionThreshold.{0, 0}
      lc18_pos := threeSplittingExclusionThreshold_pos
      I₁ := ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
      I₁_pos := integral_sinh_sq_pos_BQ }
  cuspUp := fun _ _ _ _ _ => 1
  cuspUp_pos := fun _ _ _ _ _ => one_pos
  cuspRadii := fun _ _ _ _ _ _ => 0
  productUp := fun _ _ _ _ _ _ _ => 1
  productUp_pos := fun _ _ _ _ _ _ _ => one_pos
  tailLow := fun _ _ _ _ _ _ _ _ => 0
  fixedConstants := ∅

theorem nonempty_partialBoundaryThresholdValidityV2_BQ (K : ℕ) :
    PartialBoundaryThresholdValidityV2_BQ K (boundaryEarlyDataV3_BQ K) (boundaryThresholdsV3_BQ K) ∧
      ∃ R : BoundaryRegisterV2 (boundaryEarlyDataV3_BQ K) (boundaryThresholdsV3_BQ K),
        R.later.excl.β₃ ≤ threeSplittingExclusionThreshold.{0, 0} := by
  obtain ⟨hN, hP, hPs, hPz, hL, hΞ, hΞr, -⟩ := closedEarlyDataV3_fields_VAL3 K
  have hv : PartialBoundaryThresholdValidityV2_BQ K (boundaryEarlyDataV3_BQ K)
      (boundaryThresholdsV3_BQ K) :=
    ⟨hN, hP, hPs, hPz, hL, hΞ, hΞr, fun _ _ _ => le_rfl, fun _ _ _ => rfl⟩
  obtain ⟨R⟩ := exists_boundaryRegisterV2 (boundaryEarlyDataV3_BQ K) (boundaryThresholdsV3_BQ K)
  exact ⟨hv, R, hv.β₃_le_BQ R⟩

theorem BoundaryStrategyRefinesV2_BQ.refl_BQ {D : BoundaryEarlyData} (T : BoundaryThresholdsV2 D) :
    BoundaryStrategyRefinesV2_BQ T T where
  ϑUp_le := fun _ => le_rfl
  shortUp_le := fun _ _ => le_rfl
  bcgUp_le := fun _ _ => le_rfl
  interior_refines := fun _ _ _ =>
    { Nb_eq := rfl, cw_eq := rfl, I₁_eq := rfl, LmaxLow_eq := rfl, endpointUp_eq := rfl,
      circleUp_le := fun _ _ _ _ => le_rfl, lc18_le := le_rfl, β₂Up_le := fun _ _ _ => le_rfl,
      ΔLow_ge := fun _ _ _ _ => le_rfl, errorsUp_le := fun _ _ _ => le_rfl,
      sectionUp_le := fun _ _ _ _ => le_rfl, lfr29W_le := fun _ _ _ _ _ => le_rfl,
      σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl, scaleUp_le := fun _ _ _ _ => le_rfl,
      wUp_le := fun _ _ _ _ _ => le_rfl, splitUp_le := fun _ _ _ _ _ => le_rfl,
      β₁Up_le := fun _ _ _ _ _ _ => le_rfl, T₀Low_ge := fun _ _ _ _ _ _ _ => le_rfl,
      tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl }
  cuspUp_le := fun _ _ _ _ _ => le_rfl
  cuspRadii_ge := fun _ _ _ _ _ _ => le_rfl
  productUp_le := fun _ _ _ _ _ _ _ => le_rfl
  tailLow_ge := fun _ _ _ _ _ _ _ _ => le_rfl
  fixed_subset := subset_rfl

end DifferentialGeometry.Geometry.Collapse
