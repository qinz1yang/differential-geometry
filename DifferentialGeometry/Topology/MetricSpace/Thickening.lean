module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set Metric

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


theorem mem_thickening_of_dist_le {K : Set (EuclideanSpace ℝ (Fin 3))} {a b c' : ℝ}
    {y z : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ thickening a K)
    (hz : dist z y ≤ b) (h : a + b ≤ c') : z ∈ thickening c' K := by
  obtain ⟨w, hw, hyw⟩ := mem_thickening_iff.1 hy
  exact mem_thickening_iff.2 ⟨w, hw, (dist_triangle z y w).trans_lt (by linarith)⟩
end DifferentialGeometry.Topology
