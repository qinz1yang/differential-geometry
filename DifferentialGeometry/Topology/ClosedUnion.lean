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

theorem frontier_iUnion_of_finite_disjoint_isClosed {Y ι : Type*} [TopologicalSpace Y] [Finite ι]
    (Zs : ι → Set Y) (hcl : ∀ i, IsClosed (Zs i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Zs i) (Zs j)) :
    (∀ i, frontier (Zs i) ⊆ (interior (⋃ i, Zs i))ᶜ) ∧
    frontier (⋃ i, Zs i) = ⋃ i, frontier (Zs i) := by
  classical
  have hint : ∀ i, ∀ x ∈ Zs i, x ∈ interior (⋃ j, Zs j) → x ∈ interior (Zs i) := by
    intro i x hx hint
    rw [mem_interior] at hint ⊢
    obtain ⟨U, hUsub, hUo, hxU⟩ := hint
    have hV : IsOpen (U ∩ ⋂ j ∈ ({i}ᶜ : Set ι), (Zs j)ᶜ) :=
      hUo.inter ((toFinite _).isOpen_biInter fun j _ => (hcl j).isOpen_compl)
    refine ⟨U ∩ ⋂ j ∈ ({i}ᶜ : Set ι), (Zs j)ᶜ, ?_, hV, hxU, ?_⟩
    · intro y ⟨hyU, hyI⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hUsub hyU)
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd hj (mem_iInter₂.mp hyI j hji)
    · exact mem_iInter₂.mpr fun j hj =>
        Set.disjoint_left.mp (hdisj i j (Ne.symm hj)) hx
  have hfr : ∀ i, frontier (Zs i) ⊆ (interior (⋃ i, Zs i))ᶜ := by
    intro i x hx hxi
    rw [(hcl i).frontier_eq] at hx
    exact hx.2 (hint i x hx.1 hxi)
  refine ⟨hfr, Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [(isClosed_iUnion_of_finite hcl).frontier_eq] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [(hcl i).frontier_eq]
    exact ⟨hi, fun hxi => hx.2 (interior_mono (subset_iUnion Zs i) hxi)⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [(isClosed_iUnion_of_finite hcl).frontier_eq]
    rw [(hcl i).frontier_eq] at hi
    exact ⟨subset_iUnion Zs i hi.1, hfr i ((hcl i).frontier_eq ▸ hi)⟩

end DifferentialGeometry.Topology
