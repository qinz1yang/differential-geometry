module

public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Topology.Closure

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem eq_empty_of_subset_iUnion_of_isOpen_sdiff {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] {F : ι → Set X} {U : Set X} (hU : IsOpen U)
    (hsub : U ⊆ ⋃ i, F i) (hopen : ∀ i, IsOpen (U \ F i))
    (hdis : ∀ i, Disjoint U (interior (F i))) : U = ∅ := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∀ U : Set X, IsOpen U → U ⊆ ⋃ i ∈ s, F i →
      (∀ i, IsOpen (U \ F i)) → (∀ i ∈ s, Disjoint U (interior (F i))) → U = ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro U _ hsub _ _
      simpa using hsub
    | insert a s ha ih =>
      intro U hU hsub hopen hdis
      let V := U \ F a
      have hV : IsOpen V := hopen a
      have hVsub : V ⊆ ⋃ i ∈ s, F i := by
        intro x hx
        have hx' := hsub hx.1
        rw [Finset.set_biUnion_insert] at hx'
        exact hx'.resolve_left hx.2
      have hVopen : ∀ i, IsOpen (V \ F i) := by
        intro i
        have hsplit : V \ F i = (U \ F a) ∩ (U \ F i) := by
          ext x
          simp only [V, mem_sdiff, mem_inter_iff]
          tauto
        rw [hsplit]
        exact (hopen a).inter (hopen i)
      have hVdis : ∀ i ∈ s, Disjoint V (interior (F i)) :=
        fun i hi => (hdis i (Finset.mem_insert_of_mem hi)).mono_left sdiff_subset
      have hVempty : V = ∅ := ih V hV hVsub hVopen hVdis
      have hUsub : U ⊆ F a := by
        intro x hx
        by_contra hxa
        have hxV : x ∈ V := ⟨hx, hxa⟩
        rw [hVempty] at hxV
        exact hxV
      exact subset_empty_iff.1 fun x hx =>
        disjoint_left.1 (hdis a (Finset.mem_insert_self a s)) hx
          (interior_maximal hUsub hU hx)
  refine key Finset.univ U hU ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
    exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i, hi⟩
  · exact fun i => hopen i
  · exact fun i _ => hdis i

theorem eq_empty_of_subset_iUnion_closed_of_disjoint_interiors {X : Type*}
    [TopologicalSpace X] {ι : Type*} [Finite ι] {F : ι → Set X}
    (hF : ∀ i, IsClosed (F i)) {U : Set X} (hU : IsOpen U)
    (hsub : U ⊆ ⋃ i, F i) (hdis : ∀ i, Disjoint U (interior (F i))) : U = ∅ :=
  eq_empty_of_subset_iUnion_of_isOpen_sdiff hU hsub (fun i => hU.sdiff (hF i)) hdis

end DifferentialGeometry.Topology
