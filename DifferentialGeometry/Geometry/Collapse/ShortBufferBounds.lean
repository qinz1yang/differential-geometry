module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCollarScaleTolerances
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set

namespace DifferentialGeometry.Geometry.Collapse

def shortBufferStagedRequests : LocalChartFamilyCollarScaleToleranceBounds :=
  { LocalChartFamilyCollarScaleToleranceBounds.trivial with Δ := fun _ => 1200 }

theorem LocalChartFamilyScaleParameters.short_buffer_bounds (p : LocalChartFamilyScaleParameters) :
    1 ≤ p.Δ ∧ 1200 ≤ p.Δ ∧ 1000000 ≤ p.Δ ∧ p.β₂⁻¹ < p.Δ ∧ p.Δ₀ ≤ p.Δ := by
  have h6 := p.Δ_gt6
  have hβ := p.β₂_pos
  have hinv : p.β₂⁻¹ ≤ 100 / p.β₂ := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hβ.le
  exact ⟨by linarith, by linarith, h6.le, hinv.trans_lt p.Δ_gt, p.Δ₀_le⟩

theorem LocalChartFamilyScaleParameters.meets_short_buffer_request (p : LocalChartFamilyScaleParameters) :
    shortBufferStagedRequests.Δ p.toLocalChartFamilyExclusionParameters ≤ p.Δ :=
  p.short_buffer_bounds.2.1

theorem ClosedStaticChoices.short_buffer_bounds {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    {st : ClosedStage D} (la : ClosedStaticChoices D T st) :
    1 ≤ la.excl.Δ ∧ 1200 ≤ la.excl.Δ ∧ 1000000 < la.excl.Δ ∧ la.excl.β₂⁻¹ < la.excl.Δ := by
  have h := la.Δ_gt
  have h6 : (10 : ℝ) ^ 6 < la.excl.Δ := (le_max_left _ _).trans_lt h
  have h100 : 100 / la.excl.β₂ < la.excl.Δ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h
  have hβ := la.β₂_pos
  have hinv : la.excl.β₂⁻¹ ≤ 100 / la.excl.β₂ := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hβ.le
  norm_num at h6
  exact ⟨by linarith, by linarith, h6, hinv.trans_lt h100⟩

theorem LocalChartFamilyParameters.short_buffer_parameter_bounds (P : LocalChartFamilyParameters) (Rq : LocalChartFamilyToleranceBounds) {V : ℝ}
    (hV : P.T ≤ V) :
    0 ≤ P.Λ ∧ 1200 ≤ P.Δ ∧ P.μ ≤ 1 / 100 ∧ P.τ ≤ 1 / 100 ∧
      1000000 * P.Δ * P.Λ < 1 / 100000 ∧
      4 * (10 + 2 * (2000000 * P.Δ) + P.Δ / 3) ≤ c14Lmax Rq P V ∧ P.e < 1 / 40 ∧
      1600 * (1000000 * P.Δ) ≤ P.T := by
  have hb := P.short_buffer_bounds
  have hL := c14Lmax_gt Rq P V
  have hT := P.T_Δ
  have hΔ := P.Δ_gt6
  refine ⟨P.Λ_pos.le, hb.2.1, P.μ_le.trans (by norm_num), P.tau_le_one_over_ten_pow_thirty.trans (by norm_num), P.LΛ_lt,
    ?_, P.e_lt, hT⟩
  nlinarith

end DifferentialGeometry.Geometry.Collapse
