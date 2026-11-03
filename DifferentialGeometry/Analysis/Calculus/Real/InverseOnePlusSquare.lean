module

public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis.Calculus

private theorem abs_inv_one_add_sq_sub_le_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹| ≤
      (a + b) * |a - b| / ((1 + a ^ 2) * (1 + b ^ 2)) := by
  have hden : 0 < (1 + a ^ 2) * (1 + b ^ 2) := by positivity
  rw [inv_sub_inv (by positivity) (by positivity), abs_div, abs_of_pos hden]
  have hnum : |1 + b ^ 2 - (1 + a ^ 2)| = (a + b) * |a - b| := by
    rw [show 1 + b ^ 2 - (1 + a ^ 2) = (a + b) * (b - a) by ring,
      abs_mul, abs_of_nonneg (add_nonneg ha hb), abs_sub_comm]
  rw [hnum]

theorem abs_inv_one_add_sq_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹| ≤ (a + b) * |a - b| := by
  refine (abs_inv_one_add_sq_sub_le_div ha hb).trans ?_
  exact div_le_self (mul_nonneg (add_nonneg ha hb) (abs_nonneg (a - b)))
    (by nlinarith only [sq_nonneg a, sq_nonneg b,
      mul_nonneg (sq_nonneg a) (sq_nonneg b)])

theorem norm_inv_one_add_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E]
    (x y : E) :
    |(1 + ‖x‖ ^ 2)⁻¹ - (1 + ‖y‖ ^ 2)⁻¹| ≤ ‖x - y‖ := by
  have hden : 0 < (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by positivity
  refine (abs_inv_one_add_sq_sub_le_div (norm_nonneg x) (norm_nonneg y)).trans ?_
  rw [div_le_iff₀ hden]
  have hsum : ‖x‖ + ‖y‖ ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖x‖ - 1 / 2), sq_nonneg (‖y‖ - 1 / 2),
      mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
  have hdist : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  calc
    (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| ≤
        ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) * ‖x - y‖ :=
      mul_le_mul hsum hdist (abs_nonneg _) (by positivity)
    _ = ‖x - y‖ * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by ring

theorem contDiff_inv_one_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (fun x : E => (1 + ‖x‖ ^ 2)⁻¹) :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).inv (fun x => by positivity)

end DifferentialGeometry.Analysis.Calculus
