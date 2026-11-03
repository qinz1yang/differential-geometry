module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem inner_add_smul_self_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) :
    inner ℝ (α • a + β • b) (α • a + β • b) ≤
      α * inner ℝ a a + β * inner ℝ b b := by
  have hexp :
      inner ℝ (α • a + β • b) (α • a + β • b) =
        α ^ 2 * inner ℝ a a + 2 * α * β * inner ℝ a b +
          β ^ 2 * inner ℝ b b := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm b a]
    ring
  have hsq : 0 ≤ inner ℝ (a - b) (a - b) := real_inner_self_nonneg
  have hsqexp :
      inner ℝ (a - b) (a - b) =
        inner ℝ a a - 2 * inner ℝ a b + inner ℝ b b := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm b a]
    ring
  have hA : 0 ≤ inner ℝ a a := real_inner_self_nonneg
  have hB : 0 ≤ inner ℝ b b := real_inner_self_nonneg
  have h1 : 0 ≤ α * β * inner ℝ (a - b) (a - b) :=
    mul_nonneg (mul_nonneg hα hβ) hsq
  have h2 : 0 ≤ α * (1 - α - β) * inner ℝ a a :=
    mul_nonneg (mul_nonneg hα (by linarith)) hA
  have h3 : 0 ≤ β * (1 - α - β) * inner ℝ b b :=
    mul_nonneg (mul_nonneg hβ (by linarith)) hB
  rw [hexp]
  rw [hsqexp] at h1
  nlinarith

end DifferentialGeometry.Analysis.InnerProductSpace
