module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h
  nlinarith [Real.sqrt_nonneg x]

theorem exists_pos_forall_add_mul_log_inv_lt_inv (C₀ C₁ : ℝ) (_h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) :
    ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ →
      C₀ + C₁ * Real.log (1 / (4 * w)) < 1 / (2 * w) := by
  let X : ℝ := max 1 (max (2 * C₀) (16 * C₁ ^ 2))
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨1 / (4 * X), by positivity, ?_⟩
  intro w hw hwle
  have hx : X ≤ 1 / (4 * w) := by
    rw [le_div_iff₀ (by positivity)]
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * X)).mp hwle
    nlinarith
  have hxpos : 0 < 1 / (4 * w) := by positivity
  have hC₀ : C₀ ≤ (1 / (4 * w)) / 2 := by
    have h2 : 2 * C₀ ≤ X := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith
  have hC₁ : C₁ * Real.log (1 / (4 * w)) ≤ (1 / (4 * w)) / 2 := by
    have h2 : 16 * C₁ ^ 2 ≤ X := (le_max_right _ _).trans (le_max_right _ _)
    have hsqrt : 4 * C₁ ≤ Real.sqrt (1 / (4 * w)) := by
      have h4 : Real.sqrt (16 * C₁ ^ 2) ≤ Real.sqrt (1 / (4 * w)) :=
        Real.sqrt_le_sqrt (h2.trans hx)
      rwa [show 16 * C₁ ^ 2 = (4 * C₁) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at h4
    have hlog := log_le_two_mul_sqrt hxpos
    have hlog' : Real.log (1 / (4 * w)) ≤ 2 * Real.sqrt (1 / (4 * w)) := hlog
    have hmul : C₁ * Real.log (1 / (4 * w)) ≤
        C₁ * (2 * Real.sqrt (1 / (4 * w))) := mul_le_mul_of_nonneg_left hlog' h₁
    have hs : 0 ≤ Real.sqrt (1 / (4 * w)) := Real.sqrt_nonneg _
    have hsquare : Real.sqrt (1 / (4 * w)) ^ 2 = 1 / (4 * w) :=
      Real.sq_sqrt hxpos.le
    nlinarith
  have hlt : C₀ + C₁ * Real.log (1 / (4 * w)) < 1 / (2 * w) := by
    have h2 : 1 / (2 * w) = 2 * (1 / (4 * w)) := by
      field_simp
      norm_num
    rw [h2]
    nlinarith
  exact hlt

end DifferentialGeometry
