module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterWithDetailedErrors
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Geometry.Collapse

def unitClosedEarlyData : ClosedEarlyData where
  N := 0
  P := 1
  one_le_P := le_rfl
  C := fun _ => 1
  C_pos := fun _ => one_pos
  L₀ := 1
  one_le_L₀ := le_rfl
  Ξ := fun _ Γ => Γ
  Ξ_pos := fun _ _ hΓ => hΓ
  Ξ_tendsto := fun _ => tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

def unitClosedThresholds : ClosedThresholds unitClosedEarlyData where
  Nb := fun _ => 0
  Nb_nonneg := fun _ => le_rfl
  cw := fun _ => 0
  cw_nonneg := fun _ => le_rfl
  circleUp := fun _ _ _ _ => 1
  circleUp_pos := fun _ _ _ _ => one_pos
  beta3UpperBound := 1
  beta3UpperBound_pos := one_pos
  β₂Up := fun _ _ _ => 1
  β₂Up_pos := fun _ _ _ => one_pos
  ΔLow := fun _ _ _ _ => 0
  errorsUp := fun _ _ _ => 1
  errorsUp_pos := fun _ _ _ => one_pos
  sectionUp := fun _ _ _ => 1
  sectionUp_pos := fun _ _ _ => one_pos
  borderParameterBound := fun _ _ _ => 1
  borderParameterBound_pos := fun _ _ _ => one_pos
  endpointUp := fun _ _ _ => 1
  endpointUp_pos := fun _ _ _ => one_pos
  σcol := 1 / 2
  σcol_pos := by norm_num
  σcol_lt_one := by norm_num
  I₁ := 1
  I₁_pos := one_pos
  scaleUp := fun _ _ _ _ => 1
  scaleUp_pos := fun _ _ _ _ => one_pos
  wUp := fun _ _ _ _ _ => 1
  wUp_pos := fun _ _ _ _ _ => one_pos
  splitUp := fun _ _ _ _ _ => 1
  splitUp_pos := fun _ _ _ _ _ => one_pos
  β₁Up := fun _ _ _ _ _ _ => 1
  β₁Up_pos := fun _ _ _ _ _ _ => one_pos
  T₀Low := fun _ _ _ _ _ _ _ => 0
  splittingUpperScale := fun _ _ _ _ _ _ _ T₀ => T₀
  T₀_le_splittingUpperScale := fun _ _ _ _ _ _ _ _ => le_rfl
  tailLow := fun _ _ _ _ _ _ => 0
  H := fun α => (α : ℝ)
  H_tendsto := tendsto_natCast_atTop_atTop

theorem unit_closedRegister_edgeError :
    ∃ R : ClosedRegister unitClosedEarlyData unitClosedThresholds,
      5 * R.later.excl.β₂ + R.later.split.b + R.later.err.s < 1 / 1000 := by
  obtain ⟨R, -, h⟩ := exists_closedRegister_edgeError_lt unitClosedEarlyData unitClosedThresholds
  exact ⟨R, h⟩

def unitClosedThresholdsStaged : ClosedCollapseThresholds unitClosedEarlyData where
  Nb := fun _ => 0
  Nb_nonneg := fun _ => le_rfl
  cw := fun _ => 0
  cw_nonneg := fun _ => le_rfl
  circleUp := fun _ _ _ _ => 1
  circleUp_pos := fun _ _ _ _ => one_pos
  threeSplittingExclusionBound := 1
  threeSplittingExclusionBound_pos := one_pos
  β₂Up := fun _ _ _ => 1
  β₂Up_pos := fun _ _ _ => one_pos
  ΔLow := fun _ _ _ _ => 0
  errorsUp := fun _ _ _ => 1
  errorsUp_pos := fun _ _ _ => one_pos
  sectionUp := fun _ _ _ _ => 1
  sectionUp_pos := fun _ _ _ _ => one_pos
  coarseBorderBound := fun _ _ _ _ _ => 1
  coarseBorderBound_pos := fun _ _ _ _ _ => one_pos
  endpointUp := fun _ _ _ _ _ _ => 1
  endpointUp_pos := fun _ _ _ _ _ _ => one_pos
  σcolUp := fun _ _ _ _ _ _ _ => 1
  σcolUp_pos := fun _ _ _ _ _ _ _ => one_pos
  I₁ := 1
  I₁_pos := one_pos
  scaleUp := fun _ _ _ _ => 1
  scaleUp_pos := fun _ _ _ _ => one_pos
  wUp := fun _ _ _ _ _ => 1
  wUp_pos := fun _ _ _ _ _ => one_pos
  splitUp := fun _ _ _ _ _ => 1
  splitUp_pos := fun _ _ _ _ _ => one_pos
  β₁Up := fun _ _ _ _ _ _ => 1
  β₁Up_pos := fun _ _ _ _ _ _ => one_pos
  T₀Low := fun _ _ _ _ _ _ _ => 0
  volumeScale := fun _ _ _ _ _ _ _ T₀ => T₀
  T₀_le_volumeScale := fun _ _ _ _ _ _ _ _ => le_rfl
  LmaxLow := fun _ _ _ _ _ _ => 0
  tailLow := fun _ _ _ _ _ _ _ => 0
  H := fun α => (α : ℝ)
  H_tendsto := tendsto_natCast_atTop_atTop

theorem nonempty_unit_closedRegister :
    Nonempty (ClosedCollapseRegister unitClosedEarlyData unitClosedThresholdsStaged) :=
  exists_closedCollapseRegister unitClosedEarlyData unitClosedThresholdsStaged

theorem unit_closedRegister_facts :
    ∃ R : ClosedCollapseRegister unitClosedEarlyData unitClosedThresholdsStaged,
      5 * R.later.excl.β₂ + R.later.split.b + R.later.err.s < 1 / 1000 ∧
      R.β 1 < R.later.err.co.ζ ∧ R.later.err.σcol < 1 ∧
      400 * R.later.split.V < R.later.Lmax := by
  obtain ⟨R⟩ := nonempty_unit_closedRegister
  refine ⟨R, R.later.edgeError_lt_obstruction, ?_, R.later.σcol_lt_one,
    R.later.four_hundred_mul_V_lt_Lmax⟩
  rw [ClosedCollapseRegister.β_one]
  exact R.later.β₁_lt_ζ

def unitBoundaryEarlyData : BoundaryEarlyData where
  toClosedEarlyData := unitClosedEarlyData
  δStar := 1
  δStar_pos := one_pos
  C₀ := 1
  C₀_pos := one_pos

def unitBoundaryThresholds : BoundaryThresholdsWithDetailedErrors unitBoundaryEarlyData where
  ϑUp := fun _ => 1
  ϑUp_pos := fun _ => one_pos
  shortUp := fun _ _ => 1
  shortUp_pos := fun _ _ => one_pos
  bcgUp := fun _ _ => 1
  bcgUp_pos := fun _ _ => one_pos
  interior := fun _ _ _ => unitClosedThresholdsStaged
  cuspUp := fun _ _ _ _ _ => 1
  cuspUp_pos := fun _ _ _ _ _ => one_pos
  cuspRadii := fun _ _ _ _ _ _ => 0
  productUp := fun _ _ _ _ _ _ _ => 1
  productUp_pos := fun _ _ _ _ _ _ _ => one_pos
  tailLow := fun _ _ _ _ _ _ _ _ => 0
  fixedConstants := ∅

theorem unit_boundaryRegister_facts :
    ∃ R : BoundaryRegisterWithRefinedErrors unitBoundaryEarlyData unitBoundaryThresholds,
      R.later.scale.w < boundaryVolumeCap ∧ R.cuspQuality < R.later.split.β₁ := by
  obtain ⟨R⟩ := exists_boundaryRegisterWithDetailedErrors unitBoundaryEarlyData unitBoundaryThresholds
  exact ⟨R, R.w_lt_cap, R.cuspQuality_lt_β₁⟩

end DifferentialGeometry.Geometry.Collapse
