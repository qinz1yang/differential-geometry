module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

open scoped InnerProductSpace
noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem half_norm_sq_le_inner_of_norm_sub_id_le_half
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hT : ‖T - ContinuousLinearMap.id ℝ H‖ ≤ (1 / 2 : ℝ))
    (v : H) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, T v⟫_ℝ ∧
      ⟪v, T v⟫_ℝ ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hdiff : |⟪v, T v⟫_ℝ - ‖v‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    calc
      _ = |⟪v, (T - ContinuousLinearMap.id ℝ H) v⟫_ℝ| := by
        simp only [sub_apply, ContinuousLinearMap.id_apply,
          inner_sub_right, real_inner_self_eq_norm_sq]
      _ ≤ ‖v‖ * ‖(T - ContinuousLinearMap.id ℝ H) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T - ContinuousLinearMap.id ℝ H‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((T - ContinuousLinearMap.id ℝ H).le_opNorm v)
          (norm_nonneg v)
      _ ≤ ‖v‖ * ((1 / 2 : ℝ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (norm_nonneg v))
          (norm_nonneg v)
      _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ring
  obtain ⟨hl, hu⟩ := abs_le.mp hdiff
  constructor <;> nlinarith

end DifferentialGeometry.Analysis.InnerProductSpace
