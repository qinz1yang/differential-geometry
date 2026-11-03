module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_pos_forall_ne_of_compact {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {f : X × ℝ → Y} (hf : Continuous f) {Z : Set Y} (hZ : IsClosed Z)
    (h0 : ∀ x, f (x, 0) ∉ Z) :
    ∃ eps > 0, ∀ x s, |s| < eps → f (x, s) ∉ Z := by
  have hS : IsOpen (f ⁻¹' Z)ᶜ := (hZ.preimage hf).isOpen_compl
  have hsub : (univ : Set X) ×ˢ ({0} : Set ℝ) ⊆ (f ⁻¹' Z)ᶜ := by
    rintro ⟨x, s⟩ ⟨-, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact h0 x
  obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hS hsub
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V rfl)
  refine ⟨eps, heps, fun x s hs => ?_⟩
  exact hUV ⟨hU (mem_univ x), hball (by simpa [Real.dist_eq] using hs)⟩

end DifferentialGeometry.Topology
