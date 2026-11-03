module

public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem closure_component_eq_of_local_sides
    {X : Type*} [TopologicalSpace X] {U D : Set X} (hUD : U ⊆ D) (hD : IsClosed D)
    (hdense : D ⊆ closure U)
    (hlocal : ∀ y ∈ D, ∃ V : Set X, IsOpen V ∧ y ∈ V ∧ IsPreconnected (U ∩ V))
    {x : X} (hx : x ∈ U) : closure (connectedComponentIn U x) = connectedComponentIn D x := by
  have hCsub : closure (connectedComponentIn U x) ⊆ D :=
    closure_minimal ((connectedComponentIn_subset U x).trans hUD) hD
  have hdisj : Disjoint (closure (connectedComponentIn U x))
      (closure (D \ closure (connectedComponentIn U x))) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hyout
    obtain ⟨V, hVo, hyV, hconn⟩ := hlocal y (hCsub hy)
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hy V hVo hyV
    have hzU := connectedComponentIn_subset U x hzC
    have hUV : U ∩ V ⊆ connectedComponentIn U x := by
      rw [connectedComponentIn_eq hzC]
      exact hconn.subset_connectedComponentIn ⟨hzU, hzV⟩ inter_subset_left
    obtain ⟨w, hwV, hwD, hwout⟩ := mem_closure_iff.mp hyout V hVo hyV
    exact hwout (closure_mono hUV (hVo.closure_inter ⟨hdense hwD, hwV⟩))
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) hCsub
  · have hcover : connectedComponentIn D x ⊆ closure (connectedComponentIn U x) ∪
        closure (D \ closure (connectedComponentIn U x)) := by
      intro y hy
      by_cases hyC : y ∈ closure (connectedComponentIn U x)
      · exact Or.inl hyC
      · exact Or.inr (subset_closure ⟨connectedComponentIn_subset D x hy, hyC⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      _ _ isClosed_closure isClosed_closure hcover
      (by rw [hdisj.inter_eq, inter_empty]) with h | h
    · exact h
    · exact (Set.disjoint_left.mp hdisj (subset_closure (mem_connectedComponentIn hx))
        (h (mem_connectedComponentIn (hUD hx)))).elim

end DifferentialGeometry.Topology
