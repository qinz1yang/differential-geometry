module

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section

open Set

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isImage_image_of_subset_source (e : OpenPartialHomeomorph X Y)
    {s : Set X} (hs : s ⊆ e.source) : e.IsImage s (e '' s) := by
  apply IsImage.of_image_eq
  have ht : e '' s ⊆ e.target := by
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  rw [inter_eq_right.mpr hs, inter_eq_right.mpr ht]

theorem image_interior_of_subset_source (e : OpenPartialHomeomorph X Y)
    {s : Set X} (hs : s ⊆ e.source) : e '' interior s = interior (e '' s) := by
  have h := (e.isImage_image_of_subset_source hs).interior.image_eq
  have ht : e '' s ⊆ e.target := by
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  rw [inter_eq_right.mpr (interior_subset.trans hs),
    inter_eq_right.mpr (interior_subset.trans ht)] at h
  exact h

theorem image_frontier_of_subset_source (e : OpenPartialHomeomorph X Y)
    {s : Set X} (hs : s ⊆ e.source) (hsc : IsClosed s) (htc : IsClosed (e '' s)) :
    e '' frontier s = frontier (e '' s) := by
  have h := (e.isImage_image_of_subset_source hs).frontier.image_eq
  have ht : e '' s ⊆ e.target := by
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  rw [inter_eq_right.mpr (hsc.frontier_subset.trans hs),
    inter_eq_right.mpr (htc.frontier_subset.trans ht)] at h
  exact h

theorem closure_interior_image_of_subset_source (e : OpenPartialHomeomorph X Y)
    {s : Set X} (hs : s ⊆ e.source) (hreg : closure (interior s) = s)
    (hclosed : IsClosed (e '' s)) : closure (interior (e '' s)) = e '' s := by
  apply Subset.antisymm (closure_minimal interior_subset hclosed)
  rw [← e.image_interior_of_subset_source hs]
  have hc : ContinuousOn e (closure (interior s)) := by
    rw [hreg]
    exact e.continuousOn.mono hs
  simpa only [hreg] using hc.image_closure

end OpenPartialHomeomorph

namespace DifferentialGeometry.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem disjoint_interior_image_union (e : OpenPartialHomeomorph X Y)
    {A B : Set X} {K K' : Set Y} (hA : A ⊆ e.source) (hB : B ⊆ e.source)
    (hK : K ⊆ e.targetᶜ) (hK' : K' ⊆ e.targetᶜ) (hKK : Disjoint K K')
    (hAB : Disjoint (interior A) (interior B)) :
    Disjoint (interior (e '' A ∪ K)) (interior (e '' B ∪ K')) := by
  rw [Set.disjoint_left]
  intro y hyA hyB
  by_cases hy : y ∈ e.target
  · have hyAi : y ∈ interior (e '' A) :=
      interior_maximal (fun z hz => by
        have hzU := interior_subset hz.1
        rcases hzU with hzA | hzK
        · exact hzA
        · exact (hK hzK hz.2).elim)
        (isOpen_interior.inter e.open_target) ⟨hyA, hy⟩
    have hyBi : y ∈ interior (e '' B) :=
      interior_maximal (fun z hz => by
        have hzU := interior_subset hz.1
        rcases hzU with hzB | hzK
        · exact hzB
        · exact (hK' hzK hz.2).elim)
        (isOpen_interior.inter e.open_target) ⟨hyB, hy⟩
    rw [← e.image_interior_of_subset_source hA] at hyAi
    rw [← e.image_interior_of_subset_source hB] at hyBi
    obtain ⟨a, ha, hay⟩ := hyAi
    obtain ⟨b, hb, hby⟩ := hyBi
    have hab : a = b := e.injOn (hA (interior_subset ha)) (hB (interior_subset hb))
      (hay.trans hby.symm)
    exact Set.disjoint_left.mp hAB ha (hab ▸ hb)
  · have hAtarget : e '' A ⊆ e.target := by
      rintro z ⟨a, ha, rfl⟩
      exact e.map_source (hA ha)
    have hyK : y ∈ K := by
      have hyU := interior_subset hyA
      rcases hyU with hyA' | hyK
      · exact (hy (hAtarget hyA')).elim
      · exact hyK
    have hBtarget : e '' B ⊆ e.target := by
      rintro z ⟨b, hb, rfl⟩
      exact e.map_source (hB hb)
    have hyK' : y ∈ K' := by
      have hyU := interior_subset hyB
      rcases hyU with hyB' | hyK'
      · exact (hy (hBtarget hyB')).elim
      · exact hyK'
    exact Set.disjoint_left.mp hKK hyK hyK'

end DifferentialGeometry.Topology
