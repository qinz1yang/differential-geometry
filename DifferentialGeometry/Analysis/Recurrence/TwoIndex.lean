module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem exists_uniform_bound_of_two_index_recurrence (L : ℕ) (A : ℕ → ℝ)
    (hA : ∀ k, 0 ≤ A k) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧
      ∀ W : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ W i k) →
        (∀ i, i ≤ L → W i 0 ≤ K) →
        (∀ i k, i + k + 1 ≤ L →
          W i (k + 1) ≤ W (i + 1) k + A k * ∑ j ∈ Finset.range (k + 1), W i j) →
        ∀ i k, i + k ≤ L → W i k ≤ C := by
  have hpoint : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ W : ℕ → ℕ → ℝ, (∀ i k', 0 ≤ W i k') →
        (∀ i, i ≤ L → W i 0 ≤ K) →
        (∀ i k', i + k' + 1 ≤ L →
          W i (k' + 1) ≤ W (i + 1) k' + A k' * ∑ j ∈ Finset.range (k' + 1), W i j) →
        ∀ i, i + k ≤ L → W i k ≤ Ck := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero =>
        exact ⟨K, hK, fun W _ hBase _ i hi => hBase i (by omega)⟩
      | succ k' =>
        have hCj : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ (j < k' + 1 →
            ∀ W : ℕ → ℕ → ℝ, (∀ i k'', 0 ≤ W i k'') →
              (∀ i, i ≤ L → W i 0 ≤ K) →
              (∀ i k'', i + k'' + 1 ≤ L →
                W i (k'' + 1) ≤ W (i + 1) k'' +
                  A k'' * ∑ j' ∈ Finset.range (k'' + 1), W i j') →
              ∀ i, i + j ≤ L → W i j ≤ Cj) := by
          intro j
          by_cases hj : j < k' + 1
          · obtain ⟨C, hC0, hCb⟩ := ih j hj
            exact ⟨C, hC0, fun _ => hCb⟩
          · exact ⟨0, le_rfl, fun h => absurd h hj⟩
        choose Cj hCj0 hCjB using hCj
        have hsum0 : (0 : ℝ) ≤ ∑ j ∈ Finset.range (k' + 1), Cj j :=
          Finset.sum_nonneg fun j _ => hCj0 j
        refine ⟨Cj k' + A k' * ∑ j ∈ Finset.range (k' + 1), Cj j,
          add_nonneg (hCj0 k') (mul_nonneg (hA k') hsum0), ?_⟩
        intro W hW0 hBase hOne i hik
        have h1 : W i (k' + 1) ≤ W (i + 1) k' +
            A k' * ∑ j ∈ Finset.range (k' + 1), W i j :=
          hOne i k' (by omega)
        have h2 : W (i + 1) k' ≤ Cj k' :=
          hCjB k' (by omega) W hW0 hBase hOne (i + 1) (by omega)
        have h3 : (∑ j ∈ Finset.range (k' + 1), W i j) ≤
            ∑ j ∈ Finset.range (k' + 1), Cj j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          exact hCjB j (by omega) W hW0 hBase hOne i (by omega)
        have h4 : A k' * (∑ j ∈ Finset.range (k' + 1), W i j) ≤
            A k' * ∑ j ∈ Finset.range (k' + 1), Cj j :=
          mul_le_mul_of_nonneg_left h3 (hA k')
        linarith
  choose Ck hCk0 hCkB using hpoint
  refine ⟨∑ k ∈ Finset.range (L + 1), Ck k,
    Finset.sum_nonneg fun k _ => hCk0 k, ?_⟩
  intro W hW0 hBase hOne i k hik
  have h1 : W i k ≤ Ck k := hCkB k W hW0 hBase hOne i hik
  have h2 : Ck k ≤ ∑ k' ∈ Finset.range (L + 1), Ck k' :=
    Finset.single_le_sum (f := fun k' => Ck k') (fun k' _ => hCk0 k')
      (Finset.mem_range.mpr (by omega))
  linarith

end DifferentialGeometry.Analysis
