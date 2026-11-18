module

public import Mathlib.Data.Set.Basic
public import Mathlib.Topology.Closure

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem not_mem_interior_of_mem_closure {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}
    (hx : x ∈ closure B) (hAB : Disjoint A B) : x ∉ interior A := by
  intro hint
  obtain ⟨z, hzA, hzB⟩ := mem_closure_iff.1 hx (interior A) isOpen_interior hint
  exact Set.disjoint_left.1 hAB (interior_subset hzA) hzB

end DifferentialGeometry.Topology
