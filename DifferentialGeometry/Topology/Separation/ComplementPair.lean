module

public import DifferentialGeometry.Topology.SphereSeparation.ComplementPair

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

open Set

namespace ComplementPair

variable {X : Type*} [TopologicalSpace X] {S C : Set X}

theorem eq_left_or_eq_right_of_isOpen_of_closure_subset
    (p : SphereSeparation.ComplementPair S) (hCopen : IsOpen C) (hCconn : IsConnected C)
    (hCcompl : C ⊆ Sᶜ) (hclosure : closure C ⊆ C ∪ S) :
    C = p.left ∨ C = p.right := by
  have hside : C ⊆ p.left ∨ C ⊆ p.right :=
    p.subset_left_or_subset_right hCconn.isPreconnected hCcompl
  rcases hside with hCL | hCR
  · apply Or.inl
    apply Set.Subset.antisymm hCL
    have hcover : p.left ⊆ C ∪ (closure C)ᶜ := by
      intro x hxL
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · refine Or.inr ?_
        intro hxCl
        rcases hclosure hxCl with hxC' | hxS
        · exact hxC hxC'
        · exact p.left_disjoint_sphere.le_bot ⟨hxL, hxS⟩
    have hinter : (p.left ∩ C).Nonempty := by
      obtain ⟨x, hxC⟩ := hCconn.nonempty
      exact ⟨x, hCL hxC, hxC⟩
    exact p.isConnected_left.isPreconnected.subset_left_of_subset_union
      hCopen isClosed_closure.isOpen_compl
      (by
        rw [Set.disjoint_left]
        intro x hxC hxCl
        exact hxCl (subset_closure hxC))
      hcover hinter
  · apply Or.inr
    apply Set.Subset.antisymm hCR
    have hcover : p.right ⊆ C ∪ (closure C)ᶜ := by
      intro x hxR
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · refine Or.inr ?_
        intro hxCl
        rcases hclosure hxCl with hxC' | hxS
        · exact hxC hxC'
        · exact p.right_disjoint_sphere.le_bot ⟨hxR, hxS⟩
    have hinter : (p.right ∩ C).Nonempty := by
      obtain ⟨x, hxC⟩ := hCconn.nonempty
      exact ⟨x, hCR hxC, hxC⟩
    exact p.isConnected_right.isPreconnected.subset_left_of_subset_union
      hCopen isClosed_closure.isOpen_compl
      (by
        rw [Set.disjoint_left]
        intro x hxC hxCl
        exact hxCl (subset_closure hxC))
      hcover hinter

end ComplementPair

end DifferentialGeometry.Topology
