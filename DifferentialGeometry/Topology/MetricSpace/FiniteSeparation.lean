module

public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_uniform_ball_separation {X : Type*} [MetricSpace X] {ι : Type*}
    {s : Finset ι} {E : ι → Set X} (hE : ∀ i ∈ s, IsClosed (E i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j))
    {p : ι → X} (hp : ∀ i ∈ s, p i ∈ E i) {U : Set X} (hU : IsOpen U)
    (hpU : ∀ i ∈ s, p i ∈ U) :
    ∃ δ > 0, (∀ i ∈ s, Metric.ball (p i) (2 * δ) ⊆ U) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 3 * δ ≤ dist (p i) (p j)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Metric.ball (p i) δ) (E j) := by
  classical
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ s, Metric.ball (p i) (2 * δ) ⊆ U := by
    refine (Filter.eventually_all_finite s.finite_toSet).mpr fun i hi => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (p i) (hpU i hi)
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT (half_pos hr)) fun δ hδ =>
      (_root_.Metric.ball_subset_ball (by linarith [hδ.2])).trans hball
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 3 * δ ≤ dist (p i) (p j) := by
    refine (Filter.eventually_all_finite s.finite_toSet).mpr fun i hi =>
      (Filter.eventually_all_finite s.finite_toSet).mpr fun j hj => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun δ => fun hne => absurd hij hne
    · have hpos : 0 < dist (p i) (p j) := by
        refine dist_pos.mpr fun heq => ?_
        exact Set.disjoint_left.mp (hdisj i hi j hj hij) (hp i hi) (heq ▸ hp j hj)
      exact Filter.mem_of_superset
        (Ioo_mem_nhdsGT (by positivity : 0 < dist (p i) (p j) / 3)) fun δ hδ =>
        fun _ => by linarith [hδ.2]
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Metric.ball (p i) δ) (E j) := by
    refine (Filter.eventually_all_finite s.finite_toSet).mpr fun i hi =>
      (Filter.eventually_all_finite s.finite_toSet).mpr fun j hj => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun δ => fun hne => absurd hij hne
    · have hnot : p i ∉ E j := fun hmem =>
        Set.disjoint_left.mp (hdisj i hi j hj hij) (hp i hi) hmem
      obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.mp (hE j hj).isOpen_compl (p i) hnot
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun δ hδ => fun _ => ?_
      rw [Set.disjoint_left]
      intro x hxball hxE
      exact hrE (_root_.Metric.ball_subset_ball hδ.2.le hxball) hxE
  obtain ⟨δ, hδ0, h1', h2', h3'⟩ := (h0.and (h1.and (h2.and h3))).exists
  exact ⟨δ, hδ0, h1', h2', h3'⟩

end DifferentialGeometry.Topology
