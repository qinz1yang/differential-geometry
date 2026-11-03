module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Analysis.Estimates

theorem sum_range_le_mul_sum_range_of_le_window {R : Type*} [Semiring R] [LinearOrder R]
    [IsOrderedRing R] (P w : ℕ) (φ A B : ℕ → R) (hφ : ∀ c, 0 ≤ φ c)
    (hB : ∀ e, 0 ≤ B e)
    (h : ∀ c < P, A c ≤ φ c * ∑ e ∈ Finset.range (c + w + 1), B e) :
    ∑ c ∈ Finset.range P, A c ≤
      (∑ c ∈ Finset.range P, φ c) * ∑ e ∈ Finset.range (P + w), B e := by
  have hterm : ∀ c ∈ Finset.range P,
      A c ≤ φ c * ∑ e ∈ Finset.range (P + w), B e := by
    intro c hc
    rw [Finset.mem_range] at hc
    refine le_trans (h c hc) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hφ c)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hB e)
    exact Finset.range_subset_range.mpr (by omega)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]

end DifferentialGeometry.Analysis.Estimates
