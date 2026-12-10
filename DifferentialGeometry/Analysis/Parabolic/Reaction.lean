module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Norm

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

open DifferentialGeometry.Geometry.TensorField.Coordinates
open scoped BigOperators

theorem abs_starReaction_le {Idx : Type*} [Fintype Idx] {k : ℕ}
    (Tk : (Fin (4 + k) → Idx) → ℝ)
    (star : ℕ → (Fin (4 + k) → Idx) → ℝ)
    (w : ℕ → ℝ)
    (hwk : compNormSqMulti Tk = w k)
    (hstar : ∀ j ∈ Finset.range (k + 1), ∀ m : Fin (4 + k) → Idx,
      |star j m| ≤
        (Fintype.card Idx : ℝ) ^ 2 * (Real.sqrt (w j) * Real.sqrt (w (k - j)))) :
    |∑ j ∈ Finset.range (k + 1),
        2 * ∑ m : Fin (4 + k) → Idx, Tk m * star j m| ≤
      ∑ j ∈ Finset.range (k + 1),
        (2 * (Fintype.card Idx : ℝ) ^ (6 + k)) *
          Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k) := by
  classical
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun j hj => ?_
  rw [abs_mul]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h2]
  have hsqrtk : 0 ≤ Real.sqrt (w k) := Real.sqrt_nonneg _
  have hinner :
      |∑ m : Fin (4 + k) → Idx, Tk m * star j m| ≤
        ∑ m : Fin (4 + k) → Idx,
          (Real.sqrt (w k) *
            ((Fintype.card Idx : ℝ) ^ 2 *
              (Real.sqrt (w j) * Real.sqrt (w (k - j))))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun m _ => ?_
    rw [abs_mul]
    have hTk : |Tk m| ≤ Real.sqrt (w k) := by
      rw [← hwk]
      exact abs_le_sqrt_compNormSqMulti Tk m
    have hst : |star j m| ≤
        (Fintype.card Idx : ℝ) ^ 2 * (Real.sqrt (w j) * Real.sqrt (w (k - j))) :=
      hstar j hj m
    exact mul_le_mul hTk hst (abs_nonneg _) hsqrtk
  have hcardpi :
      (Fintype.card (Fin (4 + k) → Idx) : ℝ) =
        (Fintype.card Idx : ℝ) ^ (4 + k) := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Finset.card_univ]
  have hcard :
      (∑ m : Fin (4 + k) → Idx,
          (Real.sqrt (w k) *
            ((Fintype.card Idx : ℝ) ^ 2 *
              (Real.sqrt (w j) * Real.sqrt (w (k - j)))))) =
        (Fintype.card Idx : ℝ) ^ (4 + k) *
          (Real.sqrt (w k) *
            ((Fintype.card Idx : ℝ) ^ 2 *
              (Real.sqrt (w j) * Real.sqrt (w (k - j))))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardpi]
  have hpow :
      (Fintype.card Idx : ℝ) ^ (4 + k) * (Fintype.card Idx : ℝ) ^ 2 =
        (Fintype.card Idx : ℝ) ^ (6 + k) := by
    rw [← pow_add]
    congr 1
    ring
  calc
    2 * |∑ m : Fin (4 + k) → Idx, Tk m * star j m|
        ≤ 2 * ((Fintype.card Idx : ℝ) ^ (4 + k) *
            (Real.sqrt (w k) *
              ((Fintype.card Idx : ℝ) ^ 2 *
                (Real.sqrt (w j) * Real.sqrt (w (k - j)))))) := by
          exact mul_le_mul_of_nonneg_left (le_trans hinner (le_of_eq hcard)) (by norm_num)
    _ = (2 * (Fintype.card Idx : ℝ) ^ (6 + k)) *
          Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k) := by
          rw [← hpow]
          ring

end Parabolic
end Analysis
end DifferentialGeometry

end
