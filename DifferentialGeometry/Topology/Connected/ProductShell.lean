module

public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.Connected.Separation

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem subset_interior_of_separates {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [ConnectedSpace Y] {f : Y × unitInterval → X} (hf : Topology.IsEmbedding f) {C : Set X}
    (hC : IsPreconnected C)
    (hsep : Separates C (f '' (univ ×ˢ ({0} : Set unitInterval)))
      (f '' (univ ×ˢ ({1} : Set unitInterval))))
    (hfront : frontier (range f) ⊆
      f '' (univ ×ˢ ({0} : Set unitInterval)) ∪ f '' (univ ×ˢ ({1} : Set unitInterval))) :
    C ⊆ interior (range f) := by
  obtain ⟨U, V, hU, hV, hUV, hUnion, hHU, hKV⟩ := hsep
  have hUC : U ⊆ Cᶜ := by rw [← hUnion]; exact subset_union_left
  have hVC : V ⊆ Cᶜ := by rw [← hUnion]; exact subset_union_right
  have hHne : (f '' (univ ×ˢ ({0} : Set unitInterval))).Nonempty :=
    ⟨f (Classical.arbitrary Y, 0), (Classical.arbitrary Y, 0), ⟨trivial, rfl⟩, rfl⟩
  have hKne : (f '' (univ ×ˢ ({1} : Set unitInterval))).Nonempty :=
    ⟨f (Classical.arbitrary Y, 1), (Classical.arbitrary Y, 1), ⟨trivial, rfl⟩, rfl⟩
  have hconn : IsConnected (range f) := isConnected_range hf.continuous
  have hmeet : (range f ∩ C).Nonempty := by
    rcases Set.eq_empty_or_nonempty (range f ∩ C) with h | h
    · exfalso
      have hsub : range f ⊆ U ∪ V := by
        intro x hx
        have hxC : x ∈ Cᶜ := by
          intro hxC
          have hne : (range f ∩ C).Nonempty := ⟨x, hx, hxC⟩
          rw [h] at hne
          exact hne.ne_empty rfl
        rw [hUnion]
        exact hxC
      rcases hconn.isPreconnected.subset_or_subset hU hV hUV hsub with hU' | hV'
      · obtain ⟨y, hy⟩ := hKne
        exact Set.disjoint_left.mp hUV (hU' (image_subset_range f _ hy)) (hKV hy)
      · obtain ⟨y, hy⟩ := hHne
        exact Set.disjoint_left.mp hUV (hHU hy) (hV' (image_subset_range f _ hy))
    · exact h
  obtain ⟨x, hxrange, hxC⟩ := hmeet
  have hdisj : Disjoint C (frontier (range f)) := by
    refine Set.disjoint_left.mpr fun y hy hyf => ?_
    rcases hfront hyf with hyH | hyK
    · exact hUC (hHU hyH) hy
    · exact hVC (hKV hyK) hy
  have hxint : x ∈ interior (range f) :=
    (mem_interior_iff_notMem_frontier hxrange).mpr fun hxf =>
      Set.disjoint_left.mp hdisj hxC hxf
  refine hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) ?_
    ⟨x, hxC, hxint⟩
  intro y hy
  by_cases hyt : y ∈ closure (range f)
  · by_contra hyi
    exact Set.disjoint_left.mp hdisj hy ⟨hyt, fun h => hyi (Or.inl h)⟩
  · exact Or.inr hyt

end DifferentialGeometry.Topology
