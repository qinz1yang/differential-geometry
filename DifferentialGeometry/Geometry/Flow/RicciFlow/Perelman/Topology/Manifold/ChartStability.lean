module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.Manifold

theorem exists_chart_stability_scales_of_isCompact
    {n : ℕ} {X Y ι : Type*} [TopologicalSpace X] [MetricSpace Y]
    {C : ι → Set X} {h : X → Y} {ε : ι → ℝ}
    (charts : Set (OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n))))
    (hC : ∀ i, IsCompact (C i)) (hh : ∀ i, ContinuousOn h (C i))
    (hε : ∀ i, 0 < ε i)
    (hchart : ∀ i, ∃ c ∈ charts, h '' C i ⊆ c.source) :
    ∃ (c : ι → OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n))) (δ : ι → ℝ),
      (∀ i, c i ∈ charts) ∧
      (∀ i, 0 < δ i) ∧ (∀ i, δ i < ε i) ∧
      ∀ G : ι → X → Y, (∀ i, ∀ x ∈ C i, dist (G i x) (h x) < δ i) →
        ∀ i, G i '' C i ⊆ (c i).source := by
  classical
  choose c hc hsource using hchart
  have hr (i : ι) : ∃ r : ℝ, 0 < r ∧
      Metric.cthickening r (h '' C i) ⊆ (c i).source :=
    ((hC i).image_of_continuousOn (hh i)).exists_cthickening_subset_open
      (c i).open_source (hsource i)
  choose r hr hcontain using hr
  let δ (i : ι) := min (ε i) (r i) / 2
  have hδ (i : ι) : 0 < δ i := half_pos (lt_min (hε i) (hr i))
  have hδε (i : ι) : δ i < ε i :=
    (half_lt_self (lt_min (hε i) (hr i))).trans_le (min_le_left _ _)
  have hδr (i : ι) : δ i < r i :=
    (half_lt_self (lt_min (hε i) (hr i))).trans_le (min_le_right _ _)
  refine ⟨c, δ, hc, hδ, hδε, fun G hG i => ?_⟩
  rintro y ⟨x, hx, rfl⟩
  apply hcontain i
  apply Metric.thickening_subset_cthickening
  exact Metric.mem_thickening_iff.mpr ⟨h x, ⟨x, hx, rfl⟩, (hG i x hx).trans (hδr i)⟩

end DifferentialGeometry.Topology.Manifold
