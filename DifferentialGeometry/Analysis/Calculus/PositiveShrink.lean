module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem exists_pos_le_of_mul_le_half_and_sq_le
    {ι : Type*} {Λ : ℝ} (hΛ : 0 < Λ) {δ Cb : ι → ℝ}
    (hδ : ∀ i, 0 < δ i) (hCb : ∀ i, 0 < Cb i) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i ∧ d i ≤ δ i) ∧
      (∀ i, Λ * d i ≤ 1 / 2) ∧ (∀ i, 2 * d i ^ 2 ≤ Cb i) := by
  let d : ι → ℝ := fun i => min (δ i) (min (1 / (2 * Λ)) (Real.sqrt (Cb i / 2)))
  have hd : ∀ i, 0 < d i ∧ d i ≤ δ i := by
    intro i
    have h1 : 0 < min (1 / (2 * Λ)) (Real.sqrt (Cb i / 2)) :=
      lt_min (one_div_pos.mpr (mul_pos (by norm_num) hΛ))
        (Real.sqrt_pos.mpr (div_pos (hCb i) (by norm_num)))
    exact ⟨lt_min (hδ i) h1, min_le_left _ _⟩
  refine ⟨d, hd, ?_, ?_⟩
  · intro i
    have hle : d i ≤ 1 / (2 * Λ) :=
      (min_le_right (δ i) (min (1 / (2 * Λ)) (Real.sqrt (Cb i / 2)))).trans
        (min_le_left _ _)
    have hmul : Λ * d i ≤ Λ * (1 / (2 * Λ)) :=
      mul_le_mul_of_nonneg_left hle hΛ.le
    have heq : Λ * (1 / (2 * Λ)) = 1 / 2 := by field_simp
    linarith
  · intro i
    have hle : d i ≤ Real.sqrt (Cb i / 2) :=
      (min_le_right (δ i) (min (1 / (2 * Λ)) (Real.sqrt (Cb i / 2)))).trans
        (min_le_right _ _)
    have hsq : d i ^ 2 ≤ (Real.sqrt (Cb i / 2)) ^ 2 :=
      pow_le_pow_left₀ (hd i).1.le hle 2
    have hsqrt : (Real.sqrt (Cb i / 2)) ^ 2 = Cb i / 2 :=
      Real.sq_sqrt (div_pos (hCb i) (by norm_num)).le
    linarith

end DifferentialGeometry.Analysis
