module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterWithDetailedErrors
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowsStrategy
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterProvenance

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

structure PartialBoundaryThresholdValidity (K : ℕ) (D : BoundaryEarlyData)
    (T : BoundaryThresholdsWithDetailedErrors D) : Prop where
  N_ge : gafMultiplicity ≤ D.N
  P_ge : cgpProfileBound ≤ D.P
  P_ge_sgp : sgpProfileBound ≤ D.P
  P_ge_zero : zeroProfileBound ≤ D.P
  L₀_ge : gafDerivativeBound ≤ D.L₀
  Ξ_isSmoothingModulus : ∀ j, isSmoothingModulus (gafStageDim j) K (5 / 3) (D.Ξ j)
  Ξ_range : ∀ (st : ClosedStage D.toClosedEarlyData) j,
    smoothingModulusAt (gafStageDim j) K (5 / 3) (D.Ξ j) (st.Γ j)
  threshold_le_threeSplittingExclusionThreshold : ∀ ϑ sh bc, (T.interior ϑ sh bc).threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}
  I₁_eq : ∀ ϑ sh bc, (T.interior ϑ sh bc).I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2

structure BoundaryStrategyRefines {D : BoundaryEarlyData} (T U : BoundaryThresholdsWithDetailedErrors D) :
    Prop where
  ϑUp_le : ∀ st, T.ϑUp st ≤ U.ϑUp st
  shortUp_le : ∀ st ϑ, T.shortUp st ϑ ≤ U.shortUp st ϑ
  bcgUp_le : ∀ st ϑ, T.bcgUp st ϑ ≤ U.bcgUp st ϑ
  interior_refines : ∀ ϑ sh bc, ClosedStrategyRefines (T.interior ϑ sh bc) (U.interior ϑ sh bc)
  cuspUp_le : ∀ st ϑ sh bc v, T.cuspUp st ϑ sh bc v ≤ U.cuspUp st ϑ sh bc v
  cuspRadii_ge : ∀ st ϑ sh bc v q, U.cuspRadii st ϑ sh bc v q ≤ T.cuspRadii st ϑ sh bc v q
  productUp_le : ∀ st ϑ sh bc v q H, T.productUp st ϑ sh bc v q H ≤ U.productUp st ϑ sh bc v q H
  tailLow_ge : ∀ st ϑ sh bc v q H r, U.tailLow st ϑ sh bc v q H r ≤ T.tailLow st ϑ sh bc v q H r
  fixed_subset : U.fixedConstants ⊆ T.fixedConstants

namespace PartialBoundaryThresholdValidity

variable {K : ℕ} {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D}

theorem β₃_le (hv : PartialBoundaryThresholdValidity K D T) (R : BoundaryRegisterWithRefinedErrors D T) :
    R.later.excl.β₃ ≤ threeSplittingExclusionThreshold.{0, 0} :=
  (R.later.β₃_lt.trans_le (hv.threshold_le_threeSplittingExclusionThreshold R.ϑ R.shortErr R.bcgErr)).le

theorem toClosed_threshold_le_and_integral_sinh_sq (hv : PartialBoundaryThresholdValidity K D T)
    (ϑ : Fin 3 → ℝ) (sh bc : ℝ) :
    (T.toClosed ϑ sh bc).threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0} ∧
      (T.toClosed ϑ sh bc).I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 :=
  ⟨hv.threshold_le_threeSplittingExclusionThreshold ϑ sh bc, hv.I₁_eq ϑ sh bc⟩

end PartialBoundaryThresholdValidity

namespace BoundaryStrategyRefines

variable {D : BoundaryEarlyData} {T U : BoundaryThresholdsWithDetailedErrors D}

theorem ϑ_lt (h : BoundaryStrategyRefines T U) (R : BoundaryRegisterWithRefinedErrors D T) (j : Fin 3) :
    R.ϑ j < U.ϑUp R.stage :=
  ((R.ϑ_lt j).trans_le (min_le_right _ _)).trans_le (h.ϑUp_le R.stage)

theorem tailLow_le (h : BoundaryStrategyRefines T U) (R : BoundaryRegisterWithRefinedErrors D T) :
    U.tailLow R.stage R.ϑ R.shortErr R.bcgErr R.later.values R.cuspQuality R.cuspRadius
      R.physicalScale ≤ R.tail :=
  (h.tailLow_ge _ _ _ _ _ _ _ _).trans R.tail_ge

theorem cuspQuality_lt (h : BoundaryStrategyRefines T U) (R : BoundaryRegisterWithRefinedErrors D T) :
    R.cuspQuality < U.cuspUp R.stage R.ϑ R.shortErr R.bcgErr R.later.values :=
  (R.cuspQuality_lt.trans_le (min_le_left _ _)).trans_le (h.cuspUp_le _ _ _ _ _)

end BoundaryStrategyRefines

def boundaryEarlyData (K : ℕ) : BoundaryEarlyData :=
  { closedEarlyData K with δStar := 1, δStar_pos := one_pos, C₀ := 1, C₀_pos := one_pos }

def boundaryThresholds (K : ℕ) : BoundaryThresholdsWithDetailedErrors (boundaryEarlyData K) where
  ϑUp := fun _ => 1
  ϑUp_pos := fun _ => one_pos
  shortUp := fun _ _ => 1
  shortUp_pos := fun _ _ => one_pos
  bcgUp := fun _ _ => 1
  bcgUp_pos := fun _ _ => one_pos
  interior := fun _ _ _ =>
    { partialRowsStrategy (boundaryEarlyData K).toClosedEarlyData with
      threeSplittingExclusionBound := threeSplittingExclusionThreshold.{0, 0}
      threeSplittingExclusionBound_pos := threeSplittingExclusionThreshold_pos
      I₁ := ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
      I₁_pos := VolumeComparison.sectionalThree_hyperbolic_integral_pos }
  cuspUp := fun _ _ _ _ _ => 1
  cuspUp_pos := fun _ _ _ _ _ => one_pos
  cuspRadii := fun _ _ _ _ _ _ => 0
  productUp := fun _ _ _ _ _ _ _ => 1
  productUp_pos := fun _ _ _ _ _ _ _ => one_pos
  tailLow := fun _ _ _ _ _ _ _ _ => 0
  fixedConstants := ∅

theorem nonempty_partialBoundaryThresholdValidity (K : ℕ) :
    PartialBoundaryThresholdValidity K (boundaryEarlyData K) (boundaryThresholds K) ∧
      ∃ R : BoundaryRegisterWithRefinedErrors (boundaryEarlyData K) (boundaryThresholds K),
        R.later.excl.β₃ ≤ threeSplittingExclusionThreshold.{0, 0} := by
  obtain ⟨hN, hP, hPs, hPz, hL, hΞ, hΞr, -⟩ := closedEarlyData_fields K
  have hv : PartialBoundaryThresholdValidity K (boundaryEarlyData K)
      (boundaryThresholds K) :=
    ⟨hN, hP, hPs, hPz, hL, hΞ, hΞr, fun _ _ _ => le_rfl, fun _ _ _ => rfl⟩
  obtain ⟨R⟩ := exists_boundaryRegisterWithDetailedErrors (boundaryEarlyData K) (boundaryThresholds K)
  exact ⟨hv, R, hv.β₃_le R⟩

protected theorem BoundaryStrategyRefines.refl {D : BoundaryEarlyData} (T : BoundaryThresholdsWithDetailedErrors D) :
    BoundaryStrategyRefines T T where
  ϑUp_le := fun _ => le_rfl
  shortUp_le := fun _ _ => le_rfl
  bcgUp_le := fun _ _ => le_rfl
  interior_refines := fun _ _ _ =>
    { Nb_eq := rfl, cw_eq := rfl, I₁_eq := rfl, LmaxLow_eq := rfl, endpointUp_eq := rfl,
      circleUp_le := fun _ _ _ _ => le_rfl, threeSplittingExclusionBound_le := le_rfl, β₂Up_le := fun _ _ _ => le_rfl,
      ΔLow_ge := fun _ _ _ _ => le_rfl, errorsUp_le := fun _ _ _ => le_rfl,
      sectionUp_le := fun _ _ _ _ => le_rfl, coarseBorderScale_le := fun _ _ _ _ _ => le_rfl,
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
