module

public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem Set.ncard_add_two_of_diff_pair {S S' : Set Circle} (hS : S.Finite) {a b : Circle}
    (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (h : ∀ z, z ∈ S' ↔ z ∈ S ∧ z ≠ a ∧ z ≠ b) :
    S'.ncard + 2 = S.ncard := by
  have hS' : S' = S \ {a, b} := by
    ext z
    rw [h, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  rw [hS', ← ncard_pair hab]
  exact ncard_sdiff_add_ncard_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)) hS

end DifferentialGeometry.Analysis
