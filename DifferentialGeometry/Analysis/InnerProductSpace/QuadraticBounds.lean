module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem inner_sq_bounds_of_norm_le_and_dual_lower_bound
    {V W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : Set V) (A : V → W) {γ β : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 10) (hβ : 0 ≤ β) (hβγ : β ≤ γ / 2)
    (hup : ∀ w ∈ S, ‖A w‖ ≤ 1 + γ)
    (hlow : ∀ ξ : W, ‖ξ‖ = 1 → ∃ w ∈ S, 1 - (γ + β) < inner ℝ (A w) ξ) :
    ∀ ξ : W, ‖ξ‖ = 1 →
      (∀ w ∈ S, inner ℝ (A w) ξ ^ 2 ≤ 1 + 3 * γ) ∧
      ∃ w ∈ S, 0 < inner ℝ (A w) ξ ∧ 1 - 3 * γ ≤ inner ℝ (A w) ξ ^ 2 := by
  intro ξ hξ
  refine ⟨fun w hw => ?_, ?_⟩
  · have h1 : |inner ℝ (A w) ξ| ≤ 1 + γ := by
      have h := abs_real_inner_le_norm (A w) ξ
      rw [hξ, mul_one] at h
      exact h.trans (hup w hw)
    have h2 : inner ℝ (A w) ξ ^ 2 ≤ (1 + γ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  · obtain ⟨w, hw, hlt⟩ := hlow ξ hξ
    have hpos : 0 < 1 - (γ + β) := by linarith
    refine ⟨w, hw, hpos.trans hlt, ?_⟩
    have h2 : (1 - (γ + β)) ^ 2 ≤ inner ℝ (A w) ξ ^ 2 :=
      pow_le_pow_left₀ hpos.le hlt.le 2
    nlinarith

end DifferentialGeometry.Analysis
