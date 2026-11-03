module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem norm_apply_sub_apply_le {U G F : Type*} [NormedAddCommGroup U]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : U → G →L[ℝ] F) {u₁ u₂ : U} {d₁ d₂ : G} {L K : ℝ}
    (hA : ‖A u₁ - A u₂‖ ≤ L * ‖u₁ - u₂‖) (hK : ‖A u₂‖ ≤ K) :
    ‖A u₁ d₁ - A u₂ d₂‖ ≤ L * ‖u₁ - u₂‖ * ‖d₁‖ + K * ‖d₁ - d₂‖ := by
  have hsplit :
      A u₁ d₁ - A u₂ d₂ =
        (A u₁ - A u₂) d₁ + A u₂ (d₁ - d₂) := by
    simp only [sub_apply, map_sub]
    abel
  rw [hsplit]
  calc
    ‖(A u₁ - A u₂) d₁ + A u₂ (d₁ - d₂)‖
        ≤ ‖(A u₁ - A u₂) d₁‖ + ‖A u₂ (d₁ - d₂)‖ := norm_add_le _ _
    _ ≤ (‖A u₁ - A u₂‖ * ‖d₁‖) +
          (‖A u₂‖ * ‖d₁ - d₂‖) :=
      add_le_add ((A u₁ - A u₂).le_opNorm d₁) ((A u₂).le_opNorm (d₁ - d₂))
    _ ≤ L * ‖u₁ - u₂‖ * ‖d₁‖ + K * ‖d₁ - d₂‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

theorem norm_apply_apply_sub_apply_apply_le {U G H F : Type*} [NormedAddCommGroup U]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : U → G →L[ℝ] H →L[ℝ] F) {u₁ u₂ : U} {d₁ d₂ : G} {e₁ e₂ : H} {L K : ℝ}
    (hC : ‖C u₁ - C u₂‖ ≤ L * ‖u₁ - u₂‖) (hK : ‖C u₂‖ ≤ K) :
    ‖C u₁ d₁ e₁ - C u₂ d₂ e₂‖ ≤
      L * ‖u₁ - u₂‖ * ‖d₁‖ * ‖e₁‖ +
        K * ‖d₁ - d₂‖ * ‖e₁‖ +
        K * ‖d₂‖ * ‖e₁ - e₂‖ := by
  have hsplit :
      C u₁ d₁ e₁ - C u₂ d₂ e₂ =
        (C u₁ - C u₂) d₁ e₁ +
          C u₂ (d₁ - d₂) e₁ + C u₂ d₂ (e₁ - e₂) := by
    simp only [sub_apply, map_sub]
    abel
  rw [hsplit]
  calc
    ‖(C u₁ - C u₂) d₁ e₁ + C u₂ (d₁ - d₂) e₁ + C u₂ d₂ (e₁ - e₂)‖
        ≤ ‖(C u₁ - C u₂) d₁ e₁‖ + ‖C u₂ (d₁ - d₂) e₁‖ +
            ‖C u₂ d₂ (e₁ - e₂)‖ := by
          exact (norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖C u₁ - C u₂‖ * ‖d₁‖) * ‖e₁‖ +
          (‖C u₂‖ * ‖d₁ - d₂‖) * ‖e₁‖ +
          (‖C u₂‖ * ‖d₂‖) * ‖e₁ - e₂‖ := by
      exact add_le_add
        (add_le_add
          (((C u₁ - C u₂) d₁).le_opNorm e₁ |>.trans
            (mul_le_mul_of_nonneg_right ((C u₁ - C u₂).le_opNorm d₁)
              (norm_nonneg _)))
          (((C u₂) (d₁ - d₂)).le_opNorm e₁ |>.trans
            (mul_le_mul_of_nonneg_right ((C u₂).le_opNorm (d₁ - d₂))
              (norm_nonneg _))))
        (((C u₂) d₂).le_opNorm (e₁ - e₂) |>.trans
          (mul_le_mul_of_nonneg_right ((C u₂).le_opNorm d₂) (norm_nonneg _)))
    _ ≤ L * ‖u₁ - u₂‖ * ‖d₁‖ * ‖e₁‖ +
          K * ‖d₁ - d₂‖ * ‖e₁‖ +
          K * ‖d₂‖ * ‖e₁ - e₂‖ := by
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK (norm_nonneg _)) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK (norm_nonneg _)) (norm_nonneg _))

end DifferentialGeometry.Analysis
