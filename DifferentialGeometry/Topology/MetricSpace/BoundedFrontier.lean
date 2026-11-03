module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem closure_subset_of_frontier_subset_of_isPreconnected_compl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {X D : Set E}
    (hX : Bornology.IsBounded X) (hD : Bornology.IsBounded D)
    (hconn : IsPreconnected Xᶜ) (hfront : frontier D ⊆ X) :
    closure D ⊆ X := by
  have hsub : Xᶜ ⊆ interior D ∪ (closure D)ᶜ := by
    intro z hz
    by_cases hzD : z ∈ closure D
    · left
      by_contra hzi
      exact hz (hfront ⟨hzD, hzi⟩)
    · exact Or.inr hzD
  have hdisj : Disjoint (interior D) (closure D)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  rcases hconn.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hdisj
    hsub with h | h
  · exfalso
    have hcov : (univ : Set E) ⊆ X ∪ D := fun z _ => by
      by_cases hz : z ∈ X
      · exact Or.inl hz
      · exact Or.inr (interior_subset (h hz))
    exact NormedSpace.unbounded_univ ℝ E ((hX.union hD).subset hcov)
  · intro z hz
    by_contra hzX
    exact h hzX hz

end DifferentialGeometry.Topology
