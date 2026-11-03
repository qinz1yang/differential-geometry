module

public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology

theorem exists_pos_cthickening_inter_cthickening_subset_of_isCompact_isClosed {X : Type*}
    [PseudoEMetricSpace X] {A B O : Set X} (hA : IsCompact A) (hB : IsClosed B)
    (hO : IsOpen O) (hAB : A ∩ B ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ cthickening δ A ∩ cthickening δ B ⊆ O := by
  have hd : Disjoint (A \ O) B := by
    rw [Set.disjoint_left]
    exact fun x hxA hxB => hxA.2 (hAB ⟨hxA.1, hxB⟩)
  obtain ⟨r, hr, hdr⟩ := hd.exists_cthickenings (hA.diff hO) hB
  have hAO : A ⊆ O ∪ (cthickening r B)ᶜ := by
    intro x hxA
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · exact Or.inr (Set.disjoint_left.mp hdr
        (self_subset_cthickening (A \ O) ⟨hxA, hxO⟩))
  obtain ⟨s, hs, hAs⟩ := hA.exists_cthickening_subset_open
    (hO.union isClosed_cthickening.isOpen_compl) hAO
  refine ⟨min s r, lt_min hs hr, ?_⟩
  intro x hx
  rcases hAs (cthickening_mono (min_le_left s r) A hx.1) with hxO | hxB
  · exact hxO
  · exact (hxB (cthickening_mono (min_le_right s r) B hx.2)).elim

end DifferentialGeometry.Topology
