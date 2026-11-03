module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section

namespace Matrix

open scoped BigOperators

private lemma abs_mul_le_sum_sq
    {n : Type*} [Fintype n] (ξ : n → ℝ) (i j : n) :
    |ξ i * ξ j| ≤ ∑ k : n, ξ k ^ 2 := by
  classical
  have hAMGM : 2 * |ξ i * ξ j| ≤ ξ i ^ 2 + ξ j ^ 2 := by
    have h := sq_nonneg (|ξ i| - |ξ j|)
    have h_abs_sq_i : |ξ i| ^ 2 = ξ i ^ 2 := sq_abs (ξ i)
    have h_abs_sq_j : |ξ j| ^ 2 = ξ j ^ 2 := sq_abs (ξ j)
    have h_abs_mul : |ξ i * ξ j| = |ξ i| * |ξ j| := abs_mul _ _
    nlinarith [h_abs_sq_i, h_abs_sq_j, h_abs_mul,
      abs_nonneg (ξ i), abs_nonneg (ξ j)]
  have h_half_le : |ξ i * ξ j| ≤ (ξ i ^ 2 + ξ j ^ 2) / 2 := by linarith
  have h_i_le : ξ i ^ 2 ≤ ∑ k : n, ξ k ^ 2 := by
    refine Finset.single_le_sum (s := Finset.univ)
      (f := fun k : n => ξ k ^ 2) ?_ (Finset.mem_univ i)
    intro k _
    exact sq_nonneg _
  have h_j_le : ξ j ^ 2 ≤ ∑ k : n, ξ k ^ 2 := by
    refine Finset.single_le_sum (s := Finset.univ)
      (f := fun k : n => ξ k ^ 2) ?_ (Finset.mem_univ j)
    intro k _
    exact sq_nonneg _
  have h_half_total : (ξ i ^ 2 + ξ j ^ 2) / 2 ≤ ∑ k : n, ξ k ^ 2 := by
    have h_sum_le : ξ i ^ 2 + ξ j ^ 2 ≤ 2 * ∑ k : n, ξ k ^ 2 := by linarith
    linarith
  exact le_trans h_half_le h_half_total

theorem exists_quadraticForm_upper_bound_on_compact
    {X n : Type*} [TopologicalSpace X] [Fintype n]
    {K : Set X} (hK : IsCompact K)
    (A : X → Matrix n n ℝ)
    (hcont : ∀ i j, ContinuousOn (fun x => A x i j) K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ ξ : n → ℝ,
        (∑ i, ∑ j, A x i j * ξ i * ξ j) ≤ C * ∑ i, ξ i ^ 2 := by
  classical
  have hentry : ∀ i j : n, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ K, |A x i j| ≤ B := by
    intro i j
    obtain ⟨B, hB⟩ := hK.bddAbove_image ((hcont i j).abs)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro x hx
    exact (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  choose B hB_nonneg hB_bound using hentry
  let C : ℝ := ∑ i, ∑ j, B i j
  have hC_nonneg : 0 ≤ C := by
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hB_nonneg i j
  refine ⟨C, hC_nonneg, ?_⟩
  intro x hx ξ
  have hterm : ∀ i j : n,
      A x i j * ξ i * ξ j ≤ B i j * ∑ k : n, ξ k ^ 2 := by
    intro i j
    have h_abs : |A x i j| ≤ B i j := hB_bound i j x hx
    calc A x i j * ξ i * ξ j
        ≤ |A x i j * ξ i * ξ j| := le_abs_self _
      _ = |A x i j| * |ξ i * ξ j| := by
          rw [mul_assoc, abs_mul, abs_mul]
      _ ≤ B i j * |ξ i * ξ j| :=
          mul_le_mul_of_nonneg_right h_abs (abs_nonneg _)
      _ ≤ B i j * ∑ k : n, ξ k ^ 2 :=
          mul_le_mul_of_nonneg_left (abs_mul_le_sum_sq ξ i j) (hB_nonneg i j)
  calc (∑ i, ∑ j, A x i j * ξ i * ξ j)
      ≤ ∑ i, ∑ j, B i j * ∑ k : n, ξ k ^ 2 := by
        exact Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => hterm i j
    _ = C * ∑ k : n, ξ k ^ 2 := by
        simp only [C, Finset.sum_mul]

end Matrix
