module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem pi_div_pos_le_half (p : ℕ) (hp : 2 ≤ p) :
    0 < Real.pi / p ∧ Real.pi / p ≤ Real.pi / 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨div_pos Real.pi_pos (by linarith), ?_⟩
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hp'

theorem cos_two_mul_nonpos_iff {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    Real.cos (2 * θ) ≤ 0 ↔ θ ∈ Icc (Real.pi / 4) (3 * Real.pi / 4) := by
  have hπ := Real.pi_pos
  constructor
  · intro hc
    by_contra hn
    rcases not_and_or.mp hn with h | h
    · have hpos : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1], by linarith [not_le.mp h]⟩
      linarith
    · have hpos : 0 < Real.cos (2 * θ - 2 * Real.pi) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [not_le.mp h], by linarith [hθ.2]⟩
      rw [Real.cos_sub_two_pi] at hpos
      linarith
  · rintro ⟨h1, h2⟩
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

end DifferentialGeometry.Analysis
