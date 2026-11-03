module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_time_interval_with_weighted_gap_le_one
    {C M T : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 < T) :
    ∃ T' U : ℝ, T' < T ∧ T < U ∧ 2 * C * max M 1 * (U - T') ≤ 1 := by
  let K : ℝ := 4 * C * max M 1
  let ε : ℝ := min (T / 2) (1 / (K + 1))
  have hM1 : 0 ≤ max M 1 := hM.trans (le_max_left M 1)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (by norm_num) hC) hM1
  have hK1 : 0 < K + 1 := by linarith
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (by linarith) (one_div_pos.mpr hK1)
  refine ⟨T - ε, T + ε, by linarith, by linarith, ?_⟩
  have hgap : T + ε - (T - ε) = 2 * ε := by ring
  rw [hgap]
  have hcoef : 2 * C * max M 1 * (2 * ε) = K * ε := by
    dsimp [K]
    ring
  rw [hcoef]
  have hεK : ε ≤ 1 / (K + 1) := min_le_right _ _
  have hmul : K * ε ≤ K * (1 / (K + 1)) :=
    mul_le_mul_of_nonneg_left hεK hK
  have hfrac : K * (1 / (K + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ hK1]
    linarith
  linarith

end DifferentialGeometry.Analysis.Calculus
