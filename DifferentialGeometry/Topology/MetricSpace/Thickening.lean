module

public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_cthickening_inter_cthickening_subset {X : Type*} [PseudoEMetricSpace X]
    {A B : Set X} (hA : IsCompact A) (hB : IsClosed B) {O : Set X} (hO : IsOpen O)
    (h : A ∩ B ⊆ O) :
    ∃ δ > 0, Metric.cthickening δ A ∩ Metric.cthickening δ B ⊆ O := by
  have hd : Disjoint (A \ O) B := by
    rw [Set.disjoint_left]
    exact fun x hxA hxB => hxA.2 (h ⟨hxA.1, hxB⟩)
  obtain ⟨r, hr, hdr⟩ := hd.exists_cthickenings (hA.diff hO) hB
  have hAO : A ⊆ O ∪ (Metric.cthickening r B)ᶜ := by
    intro x hxA
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · exact Or.inr (Set.disjoint_left.mp hdr
        (Metric.self_subset_cthickening (A \ O) ⟨hxA, hxO⟩))
  obtain ⟨s, hs, hAs⟩ := hA.exists_cthickening_subset_open
    (hO.union Metric.isClosed_cthickening.isOpen_compl) hAO
  refine ⟨min s r, lt_min hs hr, ?_⟩
  intro x hx
  rcases hAs (Metric.cthickening_mono (min_le_left s r) A hx.1) with hxO | hxB
  · exact hxO
  · exact (hxB (Metric.cthickening_mono (min_le_right s r) B hx.2)).elim

end DifferentialGeometry.Topology
