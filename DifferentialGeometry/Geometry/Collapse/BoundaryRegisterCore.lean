module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
public import DifferentialGeometry.Geometry.Collapse.BoundaryStaticRegister
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseRegisterExamples

@[expose] public section

set_option autoImplicit false

noncomputable section

section boundaryRegisterStd

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

theorem BoundaryEarlyOver.icc {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) :
    E.σs ∈ Icc (0 : ℝ) 1 ∧ E.σc ∈ Icc (0 : ℝ) 1 ∧ E.γc ∈ Icc (0 : ℝ) 1 ∧
      E.εr ∈ Icc (0 : ℝ) 1 := by
  have h1 := E.σs_le
  have h2 := E.γc_lt
  have h3 := E.εr_pos
  have h4 : E.εr < 1 / 4 := Θ.epsilonRUpperBound_lt _
  exact ⟨⟨E.σs_pos.le, by linarith⟩, ⟨E.σc_pos.le, E.σc_lt.le⟩, ⟨E.γc_pos.le, by linarith⟩,
    ⟨h3.le, by linarith⟩⟩

theorem BoundaryRegisterOverX.std_block {Θ : BoundaryParameterThresholds}
    {χ : BoundaryChainThresholds} {E : BoundaryEarlyOverX Θ χ} {V : ℝ}
    (R : BoundaryRegisterOverX E V) :
    0 ≤ E.Λ ∧ 0 < E.Δ ∧ E.μ ≤ 1 / 100 ∧ E.τ ≤ 1 / 100 ∧ 100 * E.Δ * E.Λ ≤ 1 / 100 ∧ 0 ≤ V ∧
      0 < E.β 1 ∧ 0 < E.b ∧ E.e ≤ 1 / 10 ∧ 1 ≤ E.Δ ∧ 1000000 * E.Δ * E.Λ < 1 / 100000 ∧
      4 * (10 + 2 * (2000000 * E.Δ) + E.Δ / 3) ≤ R.Lmax ∧ E.e < 1 / 40 ∧
      1600 * (1000000 * E.Δ) ≤ E.T ∧
      E.σs ∈ Icc (0 : ℝ) 1 ∧ E.σc ∈ Icc (0 : ℝ) 1 ∧ E.γc ∈ Icc (0 : ℝ) 1 ∧
      E.εr ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := R.register_block
  obtain ⟨i1, i2, i3, i4⟩ := E.toBoundaryEarlyOver.icc
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, R.Lmax_ge_buf, E.e_lt, E.T_ge_Δ, i1, i2, i3,
    i4⟩

attribute [local instance] BoundaryStandingSequence.conn

end DifferentialGeometry.Geometry.Collapse

end boundaryRegisterStd

section unitStaticRegister

open Filter

namespace DifferentialGeometry.Geometry.Collapse

def unitClosedThresholdsStagedExtended : ClosedStaticThresholds unitClosedEarlyData where
  Nb := fun _ => 0
  Nb_nonneg := fun _ => le_rfl
  cw := fun _ => 0
  cw_nonneg := fun _ => le_rfl
  threeSplittingExclusionBound := 1
  threeSplittingExclusionBound_pos := one_pos
  circleUp := fun _ _ _ _ _ => 1
  circleUp_pos := fun _ _ _ _ _ => one_pos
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

theorem nonempty_unit_closedStaticRegister :
    Nonempty (ClosedStaticRegister unitClosedEarlyData unitClosedThresholdsStagedExtended) :=
  exists_closedStaticRegister unitClosedEarlyData unitClosedThresholdsStagedExtended

theorem unit_closedStaticRegister_facts :
    ∃ R : ClosedStaticRegister unitClosedEarlyData unitClosedThresholdsStagedExtended,
      5 * R.later.excl.β₂ + R.later.split.b + R.later.err.s < 1 / 1000 ∧
      R.β 1 < R.later.err.co.ζ ∧ R.later.err.σcol < 1 ∧
      400 * R.later.split.V < R.later.Lmax ∧
      R.later.circle.γc < unitClosedThresholdsStagedExtended.circleUp R.stage (R.β 3) R.later.circle.θs
        R.later.circle.θe R.later.circle.θ₂ ∧
      3 * R.later.circle.βc ≤ R.β 2 := by
  obtain ⟨R⟩ := nonempty_unit_closedStaticRegister
  refine ⟨R, R.later.edgeError_lt_obstruction, ?_, R.later.σcol_lt_one,
    R.later.four_hundred_mul_V_lt_Lmax, ?_, R.three_mul_βc_le_β_two⟩
  · rw [ClosedStaticRegister.β_one]
    exact R.later.β₁_lt_ζ
  · rw [ClosedStaticRegister.β_three]
    exact R.later.γc_lt

def unitBoundaryThresholdsStagedExtended : BoundaryStaticThresholds unitBoundaryEarlyData where
  ϑUp := fun _ => 1
  ϑUp_pos := fun _ => one_pos
  shortUp := fun _ _ => 1
  shortUp_pos := fun _ _ => one_pos
  bcgUp := fun _ _ => 1
  bcgUp_pos := fun _ _ => one_pos
  interior := fun _ _ _ => unitClosedThresholdsStagedExtended
  cuspUp := fun _ _ _ _ _ => 1
  cuspUp_pos := fun _ _ _ _ _ => one_pos
  cuspRadii := fun _ _ _ _ _ _ => 0
  productUp := fun _ _ _ _ _ _ _ => 1
  productUp_pos := fun _ _ _ _ _ _ _ => one_pos
  tailLow := fun _ _ _ _ _ _ _ _ => 0
  fixedConstants := ∅

theorem unit_boundaryStaticRegister_facts :
    ∃ R : BoundaryStaticRegister unitBoundaryEarlyData unitBoundaryThresholdsStagedExtended,
      R.later.scale.w < boundaryVolumeCap ∧ R.cuspQuality < R.later.split.β₁ := by
  obtain ⟨R⟩ := exists_boundary_static_register unitBoundaryEarlyData unitBoundaryThresholdsStagedExtended
  exact ⟨R, R.w_lt_cap, R.cuspQuality_lt_β₁⟩

end DifferentialGeometry.Geometry.Collapse

end unitStaticRegister
