module

public import Mathlib.Topology.Connected.Basic

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology

theorem IsPreconnected.subset_interior_or_frontier_or_compl {α : Type*} [TopologicalSpace α]
    {D F s : Set α} (hD : IsClosed D) (hF : frontier D = F)
    (hpre : IsPreconnected s) (hsat : ∀ q ∈ s, q ∈ F → s ⊆ F) :
    s ⊆ interior D ∨ s ⊆ F ∨ s ⊆ (interior D ∪ F)ᶜ := by
  classical
  by_cases hmeet : ∃ q ∈ s, q ∈ F
  · obtain ⟨q, hq, hqf⟩ := hmeet
    exact Or.inr (Or.inl (hsat q hq hqf))
  · push Not at hmeet
    have hcov : s ⊆ interior D ∪ Dᶜ := by
      intro q hq
      by_cases hqi : q ∈ interior D
      · exact Or.inl hqi
      · refine Or.inr fun hqD => ?_
        exact hmeet q hq (hF ▸ ⟨subset_closure hqD, hqi⟩)
    have hdj : Disjoint (interior D) Dᶜ :=
      Set.disjoint_left.mpr fun x hx hxc => hxc (interior_subset hx)
    rcases hpre.subset_or_subset isOpen_interior hD.isOpen_compl hdj hcov with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inr fun q hq hq' => ?_)
      rcases hq' with h1 | h1
      · exact h hq (interior_subset h1)
      · exact hmeet q hq h1

end DifferentialGeometry.Topology
