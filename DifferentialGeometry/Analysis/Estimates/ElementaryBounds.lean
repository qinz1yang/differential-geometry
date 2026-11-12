module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis.Estimates

theorem le_mul_of_inv_sq_and_two_mul_sq_le {Q r δ ρ Cb s : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hQ : Q ≤ (r ^ 2)⁻¹) (hδρ : δ * ρ ≤ r)
    (hCb : 2 * δ ^ 2 ≤ Cb) (hs : (2 * (δ ^ 2 * ρ) ^ 2)⁻¹ < s) : Q ≤ Cb * s := by
  have hpos : 0 < 2 * (δ ^ 2 * ρ) ^ 2 := by positivity
  have h1 : 1 ≤ s * (2 * (δ ^ 2 * ρ) ^ 2) := by
    have h := mul_lt_mul_of_pos_right hs hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h
    linarith
  have hs0 : 0 < s := by
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  have hδρ2 : (δ * ρ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hδρ 2
  have hA : 2 * δ ^ 2 * (s * r ^ 2) ≤ Cb * (s * r ^ 2) :=
    mul_le_mul_of_nonneg_right hCb (by positivity)
  have hB : 2 * δ ^ 2 * s * (δ * ρ) ^ 2 ≤ 2 * δ ^ 2 * s * r ^ 2 :=
    mul_le_mul_of_nonneg_left hδρ2 (by positivity)
  have hr2 : 0 < r ^ 2 := by positivity
  have hmain : 1 / r ^ 2 ≤ Cb * s := by
    rw [div_le_iff₀ hr2]
    nlinarith
  rw [one_div] at hmain
  exact hQ.trans hmain

theorem le_three_mul_of_normalized_window {h Tno c Tn σ L R τ : ℝ} (hc : 0 < c)
    (hcT : c * Tn = Tno) (h2c : 2 * c < Tno) (hT1 : 1 ≤ Tno) (hσ : Tn - 1 / 2 ≤ σ - L / R)
    (hh : h ≤ Tno + 1) (hτ : c * (σ - L / R) ≤ τ) : h ≤ 3 * τ := by
  have h1 : c * (Tn - 1 / 2) ≤ c * (σ - L / R) := mul_le_mul_of_nonneg_left hσ hc.le
  have h2 : c * (Tn - 1 / 2) = Tno - c / 2 := by
    rw [mul_sub, hcT]
    ring
  linarith

theorem exists_two_step_contraction_undershoot {δ ρ₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 < ρ₀) : ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ ρ₀ ∧ δ * ρ₀ ≤ ρ₁ ∧
      δ * ρ₁ ≤ ρ₂ ∧ ρ₂ < δ * ρ₀ := by
  have h := mul_pos hδ0 hρ
  refine ⟨δ * ρ₀, δ * (δ * ρ₀), mul_pos hδ0 h, ?_, ?_, le_rfl, le_rfl, ?_⟩ <;> nlinarith

theorem abs_le_of_differential_clause {V : Type*} (q : V → ℝ) (f h : V → ℝ) {θ C : ℝ}
    (hq : ∀ u, 0 ≤ q u) (hdiff : ∃ θ' < θ, ∀ u, |f u - h u| ≤ θ' * q u)
    (hh : ∀ u, |h u| ≤ C * q u) (u : V) : |f u| ≤ (C + θ) * q u := by
  obtain ⟨θ', hθ', hle⟩ := hdiff
  have h1 : |f u| ≤ |f u - h u| + |h u| := by
    have := abs_add_le (f u - h u) (h u)
    rwa [sub_add_cancel] at this
  have h2 : θ' * q u ≤ θ * q u := mul_le_mul_of_nonneg_right hθ'.le (hq u)
  calc |f u| ≤ |f u - h u| + |h u| := h1
    _ ≤ θ' * q u + C * q u := add_le_add (hle u) (hh u)
    _ ≤ (C + θ) * q u := by linarith

end DifferentialGeometry.Analysis.Estimates
