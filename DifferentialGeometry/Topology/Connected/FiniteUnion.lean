module

public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_subset_of_isPreconnected_subset_iUnion_of_pairwiseDisjoint
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) {A : Set X}
    (hA : IsPreconnected A) (hne : A.Nonempty) (hcov : A ⊆ ⋃ i, F i)
    (hdisj : ∀ i j, i ≠ j → Disjoint A (F i ∩ F j)) : ∃! i, A ⊆ F i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hx)
  refine ⟨i, ?_, ?_⟩
  · let V := ⋃ j : {j : ι // j ≠ i}, F j.val
    have hV : IsClosed V := isClosed_iUnion_of_finite fun j => hF j.val
    have hsub : A ⊆ F i ∪ V := by
      intro y hy
      obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcov hy)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hyj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
    have hdisjV : Disjoint A (F i ∩ V) := by
      apply disjoint_left.mpr
      rintro y hyA ⟨hyi, hyV⟩
      obtain ⟨j, hyj⟩ := mem_iUnion.mp hyV
      exact disjoint_left.mp (hdisj i j (Ne.symm j.property)) hyA ⟨hyi, hyj⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hA
      (F i) V (hF i) hV hsub (by
        rw [disjoint_iff_inter_eq_empty] at hdisjV
        exact hdisjV) with h | h
    · exact h
    · exact (disjoint_left.mp hdisjV hx ⟨hxi, h hx⟩).elim
  · intro j hj
    by_contra hji
    exact disjoint_left.mp (hdisj i j (Ne.symm hji)) hx ⟨hxi, hj hx⟩

end DifferentialGeometry.Topology
