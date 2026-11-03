module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_box_subset_of_continuousOn {S Z : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Z] {F : S × ℝ × ℝ → Z} {Ω : Set (S × ℝ × ℝ)} {T : Set Z}
    (hΩ : IsOpen Ω) (hF : ContinuousOn F Ω) (hT : IsOpen T) (z₀ : ℝ × ℝ)
    (hz₀ : ∀ s, (s, z₀) ∈ Ω ∧ F (s, z₀) ∈ T) :
    ∃ η > 0, ∀ s X Y, |X - z₀.1| < η → |Y - z₀.2| < η →
      (s, (X, Y)) ∈ Ω ∧ F (s, (X, Y)) ∈ T := by
  have hS : IsOpen (Ω ∩ F ⁻¹' T) := hF.isOpen_inter_preimage hΩ hT
  have hsub : (univ : Set S) ×ˢ ({z₀} : Set (ℝ × ℝ)) ⊆ Ω ∩ F ⁻¹' T := by
    rintro ⟨s, z⟩ ⟨-, hz⟩
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hz₀ s
  obtain ⟨U, V, -, hV, hU, hzV, hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hS hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hV z₀ (hzV rfl)
  refine ⟨η, hη, fun s X Y hX hY => ?_⟩
  have hmem : (X, Y) ∈ Metric.ball z₀ η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hX, hY⟩
  exact hUV ⟨hU (mem_univ s), hball hmem⟩

end DifferentialGeometry.Topology
