module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set Filter

namespace DifferentialGeometry.Analysis

variable {X : Type*} [TopologicalSpace X]

theorem exists_pos_mul_cube_le_of_compact
    {f u : X → ℝ} {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (hf : ContinuousOn f K) (hu : ContinuousOn u K)
    (hu_pos : ∀ x ∈ K, 0 < u x) (hu_out : ∀ x ∉ K, 0 ≤ u x)
    (hf_out : ∀ x ∉ K, f x ≤ 0) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ x, eps * f x ^ 3 ≤ u x := by
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hu
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne (hf.pow 3)
  let B : ℝ := max (f q ^ 3) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let eps : ℝ := u p / B
  have heps : 0 < eps := div_pos (hu_pos p hp) hB
  refine ⟨eps, heps, fun x => ?_⟩
  by_cases hx : x ∈ K
  · calc
      eps * f x ^ 3 ≤ eps * B :=
        mul_le_mul_of_nonneg_left ((hmax hx).trans (le_max_left _ _)) heps.le
      _ = u p := div_mul_cancel₀ _ (ne_of_gt hB)
      _ ≤ u x := hmin hx
  · have hcubic : f x ^ 3 ≤ 0 := by nlinarith [hf_out x hx, sq_nonneg (f x)]
    exact (mul_nonpos_of_nonneg_of_nonpos heps.le hcubic).trans (hu_out x hx)

end DifferentialGeometry.Analysis
