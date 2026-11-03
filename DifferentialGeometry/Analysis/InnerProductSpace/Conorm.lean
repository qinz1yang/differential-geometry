module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis

theorem conorm_homotopy {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set T) (a b : T → E) {c ε τ : ℝ}
    (ha : ∀ ξ : E, ‖ξ‖ = 1 → ∃ W ∈ S, c < inner ℝ (a W) ξ)
    (hab : ∀ W ∈ S, ‖b W - a W‖ ≤ ε) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (ξ : E) (hξ : ‖ξ‖ = 1) :
    ∃ W ∈ S, c - ε < inner ℝ ((1 - τ) • a W + τ • b W) ξ := by
  obtain ⟨W, hW, hlt⟩ := ha ξ hξ
  refine ⟨W, hW, ?_⟩
  have hbound : |inner ℝ (b W - a W) ξ| ≤ ε := by
    calc
      |inner ℝ (b W - a W) ξ| = ‖inner ℝ (b W - a W) ξ‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ‖b W - a W‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ = ‖b W - a W‖ := by rw [hξ, mul_one]
      _ ≤ ε := hab W hW
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hbound
  have hd : -ε ≤ inner ℝ (b W - a W) ξ := (abs_le.mp hbound).1
  have hτd : -ε ≤ τ * inner ℝ (b W - a W) ξ := by
    have h1 := mul_le_mul_of_nonneg_left hd hτ0
    have h2 : -ε ≤ τ * -ε := by
      have h3 : 0 ≤ (1 - τ) * ε := mul_nonneg (sub_nonneg.mpr hτ1) hε0
      nlinarith
    linarith
  have hvec : (1 - τ) • a W + τ • b W = a W + τ • (b W - a W) := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hvec, inner_add_left, inner_smul_left]
  change c - ε < inner ℝ (a W) ξ + τ * inner ℝ (b W - a W) ξ
  linarith

end DifferentialGeometry.Analysis
