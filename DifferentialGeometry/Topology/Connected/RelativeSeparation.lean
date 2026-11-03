module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Defs.Filter

@[expose] public section

open Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem IsPreconnected.subset_or_disjoint_of_mem_nhdsWithin {X : Type*} [TopologicalSpace X]
    {J F Y : Set X} (hY : IsPreconnected Y) (hYJ : Y ⊆ J) (hF : IsClosed F)
    (hloc : ∀ x ∈ Y ∩ F, F ∈ 𝓝[J] x) : Y ⊆ F ∨ Disjoint Y F := by
  have hcover : Y ⊆ interior (F ∪ Jᶜ) ∪ Fᶜ := by
    intro y hy
    by_cases hyF : y ∈ F
    · left
      obtain ⟨O, hO, hyO, hOF⟩ := mem_nhdsWithin.mp (hloc y ⟨hy, hyF⟩)
      refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hO.mem_nhds hyO) ?_)
      intro z hz
      by_cases hzJ : z ∈ J
      · exact Or.inl (hOF ⟨hz, hzJ⟩)
      · exact Or.inr hzJ
    · exact Or.inr hyF
  have hdis : Y ∩ (interior (F ∪ Jᶜ) ∩ Fᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    rcases interior_subset hy.2.1 with h | h
    · exact hy.2.2 h
    · exact h (hYJ hy.1)
  rcases isPreconnected_iff_subset_of_disjoint.mp hY _ _ isOpen_interior hF.isOpen_compl
    hcover hdis with h | h
  · left
    intro y hy
    rcases interior_subset (h hy) with h' | h'
    · exact h'
    · exact absurd (hYJ hy) h'
  · exact Or.inr (Set.disjoint_left.mpr fun y hy hyF => h hy hyF)

end DifferentialGeometry.Topology
