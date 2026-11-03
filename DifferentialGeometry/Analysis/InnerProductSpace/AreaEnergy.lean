module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace

theorem areaElement_le_energyDensity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v w : V) :
    Real.sqrt (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) ≤
      (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have hnonneg : 0 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 := by
    have h := abs_real_inner_le_norm v w
    have hsq : ⟪v, w⟫_ℝ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith
  have hsquare : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≤
      ((‖v‖ ^ 2 + ‖w‖ ^ 2) / 2) ^ 2 := by
    nlinarith [sq_nonneg (‖v‖ ^ 2 - ‖w‖ ^ 2), sq_nonneg ⟪v, w⟫_ℝ]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2)]
  exact Real.sqrt_le_sqrt hsquare

theorem areaElement_eq_energyDensity_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v w : V) :
    Real.sqrt (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) =
      (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 ↔ ⟪v, w⟫_ℝ = 0 ∧ ‖v‖ = ‖w‖ := by
  have hnonneg : 0 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 := by
    have h := abs_real_inner_le_norm v w
    have hsq : ⟪v, w⟫_ℝ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith
  constructor
  · intro h
    have hsquare : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 =
        ((‖v‖ ^ 2 + ‖w‖ ^ 2) / 2) ^ 2 := by
      rw [← h, Real.sq_sqrt hnonneg]
    have hzero : (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2 + 4 * ⟪v, w⟫_ℝ ^ 2 = 0 := by
      nlinarith
    have hdiag : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v‖ ^ 2 - ‖w‖ ^ 2), sq_nonneg ⟪v, w⟫_ℝ]
    have hinner : ⟪v, w⟫_ℝ = 0 := by
      nlinarith [sq_nonneg (‖v‖ ^ 2 - ‖w‖ ^ 2), sq_nonneg ⟪v, w⟫_ℝ]
    exact ⟨hinner, (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg w)).mp hdiag⟩
  · rintro ⟨hinner, hnorm⟩
    rw [hinner, hnorm]
    have hsquare : ‖w‖ ^ 2 * ‖w‖ ^ 2 - (0 : ℝ) ^ 2 = (‖w‖ ^ 2) ^ 2 := by ring
    rw [hsquare, Real.sqrt_sq (sq_nonneg _)]
    ring
