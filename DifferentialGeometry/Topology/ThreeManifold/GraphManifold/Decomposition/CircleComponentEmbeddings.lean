module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem circle_components :
    ∃ l : ℕ, 0 < l ∧ ∃ c : Fin l → Circle → Circle,
      ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j) := by
  have hfront : ∀ x : Circle, x ∉ frontier (univ : Set Circle) := by
    intro x hx
    rw [frontier_univ] at hx
    exact hx
  obtain ⟨m, l, e, a, c, ε, -, -, hc, -, -⟩ := finite_interval_circle_components
    (Base := Circle) (C := univ) isCompact_univ (fun x hx => absurd hx (hfront x))
  have hprod : IsEmpty (Fin m × Bool) := ⟨fun p => hfront (ε p).1 (ε p).2⟩
  have hl : 0 < l := by
    rcases e.symm (Component.of (mem_univ (1 : Circle))) with j | j
    · exact (hprod.false (j, true)).elim
    · exact j.pos
  exact ⟨l, hl, c, hc⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
