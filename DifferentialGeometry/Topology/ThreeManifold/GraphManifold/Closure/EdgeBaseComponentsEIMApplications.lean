import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.EdgeBaseComponentsEIM

/-!
# Consumer of E2: the components of the whole circle (lane S-EDGE-INT, G1)

`finite_interval_circle_components_EIM` applied to the base `Circle` with `C = univ` (compact, empty
frontier, so the domain hypothesis is vacuous): there is no interval component, there is at least
one circle component, and every circle component is a smooth embedding `S¹ → S¹`.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace GC.GraphManifold.Assembly.FC39P0

/-- The whole circle: no interval component, at least one circle component, each a smooth
embedding. -/
theorem circle_components_EIM :
    ∃ l : ℕ, 0 < l ∧ ∃ c : Fin l → Circle → Circle,
      ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j) := by
  have hfront : ∀ x : Circle, x ∉ frontier (univ : Set Circle) := by
    intro x hx
    rw [frontier_univ] at hx
    exact hx
  obtain ⟨m, l, e, a, c, ε, -, -, hc, -, -⟩ := finite_interval_circle_components_EIM
    (Base := Circle) (C := univ) isCompact_univ (fun x hx => absurd hx (hfront x))
  have hprod : IsEmpty (Fin m × Bool) := ⟨fun p => hfront (ε p).1 (ε p).2⟩
  have hl : 0 < l := by
    rcases e.symm (ActualComponent.of (mem_univ (1 : Circle))) with j | j
    · exact (hprod.false (j, true)).elim
    · exact j.pos
  exact ⟨l, hl, c, hc⟩

end GC.GraphManifold.Assembly.FC39P0
