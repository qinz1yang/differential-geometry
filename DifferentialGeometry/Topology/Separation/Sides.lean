module

public import Mathlib.Topology.Connected.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

open Set

namespace Separation

structure TwoSidedSeparation {X : Type*} [TopologicalSpace X] (S : Set X) where
  positiveSide : Set X
  negativeSide : Set X
  isOpen_positiveSide : IsOpen positiveSide
  isOpen_negativeSide : IsOpen negativeSide
  disjoint : Disjoint positiveSide negativeSide
  union_eq_compl : positiveSide ∪ negativeSide = Sᶜ
  frontier_positiveSide : frontier positiveSide = S
  frontier_negativeSide : frontier negativeSide = S

namespace TwoSidedSeparation

variable {X : Type*} [TopologicalSpace X] {S : Set X}

private theorem positiveSide_subset_compl (d : TwoSidedSeparation S) :
    d.positiveSide ⊆ Sᶜ := by
  rw [← d.union_eq_compl]
  exact subset_union_left

private theorem negativeSide_subset_compl (d : TwoSidedSeparation S) :
    d.negativeSide ⊆ Sᶜ := by
  rw [← d.union_eq_compl]
  exact subset_union_right

private theorem subset_positiveSide_or_subset_negativeSide
    (d : TwoSidedSeparation S) {C : Set X}
    (hC : IsPreconnected C) (hCS : C ⊆ Sᶜ) :
    C ⊆ d.positiveSide ∨ C ⊆ d.negativeSide := by
  apply hC.subset_or_subset d.isOpen_positiveSide d.isOpen_negativeSide d.disjoint
  simpa only [d.union_eq_compl] using hCS

end TwoSidedSeparation

end Separation

namespace TwoSidedSeparation

variable {X : Type*} [TopologicalSpace X] {S U A B : Set X}

theorem not_same_side_of_open_cover
    (d : _root_.DifferentialGeometry.Topology.Separation.TwoSidedSeparation S)
    (hSne : S.Nonempty) (hUopen : IsOpen U)
    (hSU : S ⊆ U) (hcover : A ∪ B ∪ S = U) :
    ¬ ((A ⊆ d.positiveSide ∧ B ⊆ d.positiveSide) ∨
        (A ⊆ d.negativeSide ∧ B ⊆ d.negativeSide)) := by
  rintro (⟨hAB, hBB⟩ | ⟨hAE, hBE⟩)
  · have hUc : closure d.negativeSide ⊆ Uᶜ := by
      refine closure_minimal ?_ hUopen.isClosed_compl
      intro x hx
      have hxcompl : x ∈ Sᶜ := d.negativeSide_subset_compl hx
      intro hxU
      have : x ∈ A ∪ B ∪ S := hcover ▸ hxU
      rcases this with (hxA | hxB) | hxS
      · exact Set.disjoint_left.mp d.disjoint (hAB hxA) hx
      · exact Set.disjoint_left.mp d.disjoint (hBB hxB) hx
      · exact hxcompl hxS
    have hfront : S ⊆ closure d.negativeSide := by
      simpa only [d.frontier_negativeSide] using
        (frontier_subset_closure : frontier d.negativeSide ⊆ closure d.negativeSide)
    obtain ⟨x, hxS⟩ := hSne
    exact (hUc (hfront hxS)) (hSU hxS)
  · have hUc : closure d.positiveSide ⊆ Uᶜ := by
      refine closure_minimal ?_ hUopen.isClosed_compl
      intro x hx
      have hxcompl : x ∈ Sᶜ := d.positiveSide_subset_compl hx
      intro hxU
      have : x ∈ A ∪ B ∪ S := hcover ▸ hxU
      rcases this with (hxA | hxB) | hxS
      · exact Set.disjoint_left.mp d.disjoint hx (hAE hxA)
      · exact Set.disjoint_left.mp d.disjoint hx (hBE hxB)
      · exact hxcompl hxS
    have hfront : S ⊆ closure d.positiveSide := by
      simpa only [d.frontier_positiveSide] using
        (frontier_subset_closure : frontier d.positiveSide ⊆ closure d.positiveSide)
    obtain ⟨x, hxS⟩ := hSne
    exact (hUc (hfront hxS)) (hSU hxS)

theorem subset_opposite_sides_of_open_cover
    (d : _root_.DifferentialGeometry.Topology.Separation.TwoSidedSeparation S)
    (hSne : S.Nonempty) (hUopen : IsOpen U)
    (hSU : S ⊆ U) (hcover : A ∪ B ∪ S = U)
    (hApre : IsPreconnected A) (hAc : A ⊆ Sᶜ)
    (hBpre : IsPreconnected B) (hBc : B ⊆ Sᶜ) :
    (A ⊆ d.positiveSide ∧ B ⊆ d.negativeSide) ∨
      (A ⊆ d.negativeSide ∧ B ⊆ d.positiveSide) := by
  rcases d.subset_positiveSide_or_subset_negativeSide hApre hAc with hA | hA <;>
    rcases d.subset_positiveSide_or_subset_negativeSide hBpre hBc with hB | hB
  · exact absurd (Or.inl ⟨hA, hB⟩) (not_same_side_of_open_cover d hSne hUopen hSU hcover)
  · exact Or.inl ⟨hA, hB⟩
  · exact Or.inr ⟨hA, hB⟩
  · exact absurd (Or.inr ⟨hA, hB⟩) (not_same_side_of_open_cover d hSne hUopen hSU hcover)

end TwoSidedSeparation

end DifferentialGeometry.Topology
