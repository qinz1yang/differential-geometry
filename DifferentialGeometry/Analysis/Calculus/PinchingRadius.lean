module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Neck.PinchingDatum

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.RicciFlow.Perelman

theorem exists_uniform_pinching_test_radius {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ^ 2 ≤ θ ∧
      ∀ Q : ℝ, 1 ≤ Q →
        (α / Real.sqrt Q) ^ 2 ≤ θ / Q ∧
        (α / Real.sqrt Q) ^ 4 * (4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0)) ^ 2 ≤ 1 := by
  let B := 4 * Real.sqrt 3 * (1 + Phi 4 + Phi 0)
  have hB : 0 < B := by dsimp only [B]; positivity [hPhi.pos 4, hPhi.pos 0]
  let α := min 1 (min θ (1 / B))
  have hα : 0 < α := lt_min zero_lt_one (lt_min hθ (one_div_pos.mpr hB))
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαθ : α ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hαB : α ≤ 1 / B := (min_le_right _ _).trans (min_le_right _ _)
  have hαsq : α ^ 2 ≤ α := by nlinarith
  have hαsqB : α ^ 2 * B ≤ 1 :=
    (mul_le_mul_of_nonneg_right hαsq hB.le).trans ((le_div_iff₀ hB).mp hαB)
  refine ⟨α, hα, hα1, hαsq.trans hαθ, ?_⟩
  intro Q hQ
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQpos
  have hradsq : (α / Real.sqrt Q) ^ 2 = α ^ 2 / Q := by
    rw [div_pow, Real.sq_sqrt hQpos.le]
  constructor
  · rw [hradsq]
    exact div_le_div_of_nonneg_right (hαsq.trans hαθ) hQpos.le
  have hfour := hPhi.rescale_le hQ 4
  change Q⁻¹ * Phi (Q * 4) ≤ Phi 4 at hfour
  have hfour' := (inv_mul_le_iff₀ hQpos).mp hfour
  have hzero : Phi 0 ≤ Q * Phi 0 := by nlinarith [hPhi.pos 0]
  have hin : Q + Phi (4 * Q) + Phi 0 ≤ Q * (1 + Phi 4 + Phi 0) := by
    rw [mul_comm Q 4] at hfour'
    nlinarith
  have hbound : 4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0) ≤ B * Q := by
    have hh := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 4 * Real.sqrt 3)
    dsimp only [B]
    nlinarith
  have hcurv : 0 ≤ 4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0) := by
    positivity [hPhi.pos (4 * Q), hPhi.pos 0]
  have hb2 := pow_le_pow_left₀ hcurv hbound 2
  have heq : (α / Real.sqrt Q) ^ 4 * (B * Q) ^ 2 = (α ^ 2 * B) ^ 2 := by
    have hs := Real.sq_sqrt hQpos.le
    field_simp
    nlinarith [sq_nonneg (Real.sqrt Q)]
  calc
    (α / Real.sqrt Q) ^ 4 * (4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0)) ^ 2
      ≤ (α / Real.sqrt Q) ^ 4 * (B * Q) ^ 2 := mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ = (α ^ 2 * B) ^ 2 := heq
    _ ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg α) hB.le]

end DifferentialGeometry.Analysis
