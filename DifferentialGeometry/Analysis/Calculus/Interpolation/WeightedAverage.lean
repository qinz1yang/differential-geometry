module

public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

theorem le_mul_of_le_weighted_sq_average {X a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * a ^ 2 + b ^ 2 / t) / 2) :
    X ≤ a * b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (a + b + 1) with hδdef
  have hden : 0 < a + b + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have hbδ : 0 < b + δ := by linarith
  have haδ : 0 < a + δ := by linarith
  have ht : 0 < (b + δ) / (a + δ) := div_pos hbδ haδ
  have hX := h _ ht
  have h1 : (b + δ) / (a + δ) * a ^ 2 ≤ a * b + δ * a := by
    have hkey : a ^ 2 ≤ a * (a + δ) := by nlinarith
    have hstep : (b + δ) / (a + δ) * a ^ 2 ≤
        (b + δ) / (a + δ) * (a * (a + δ)) :=
      mul_le_mul_of_nonneg_left hkey (le_of_lt ht)
    refine hstep.trans (le_of_eq ?_)
    field_simp
  have h2 : b ^ 2 / ((b + δ) / (a + δ)) ≤ a * b + δ * b := by
    rw [div_div_eq_mul_div]
    rw [div_le_iff₀ hbδ]
    nlinarith [mul_nonneg ha hδ.le, mul_nonneg hb hδ.le,
      mul_nonneg (mul_nonneg hb hδ.le) hδ.le, sq_nonneg b]
  have hsum : (((b + δ) / (a + δ)) * a ^ 2 +
      b ^ 2 / ((b + δ) / (a + δ))) / 2 ≤ a * b + δ * (a + b) / 2 := by
    have := add_le_add h1 h2
    linarith
  have hfin : δ * (a + b) / 2 ≤ ε := by
    rw [hδdef]
    rw [div_mul_eq_mul_div, div_div]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (a + b + 1) * 2)]
    nlinarith [hε.le, ha, hb]
  linarith [hX, hsum, hfin]

end Calculus
end Analysis
end DifferentialGeometry

end
