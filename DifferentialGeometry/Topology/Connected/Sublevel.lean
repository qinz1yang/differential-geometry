module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_mem_level_of_mem_sublevel_of_exists_gt
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) {x : X} {l : ℝ}
    (hx : f x ≤ l) (hgt : ∃ y, l < f y) :
    ∃ z ∈ connectedComponentIn {x | f x ≤ l} x, f z = l := by
  let S : Set X := {y | f y ≤ l}
  let T : Set X := {y | f y < l}
  let C : Set X := connectedComponentIn S x
  have hxS : x ∈ S := hx
  have hxC : x ∈ C := mem_connectedComponentIn hxS
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  have hTopen : IsOpen T := isOpen_lt hf continuous_const
  by_contra h
  push Not at h
  have hCT : C ⊆ T := fun y hy => lt_of_le_of_ne (hCS hy) (h y hy)
  have hCeq : C = connectedComponentIn T x := by
    apply le_antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hCT
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hCT hxC))
        (fun y hy => by
          change f y ≤ l
          exact le_of_lt (connectedComponentIn_subset T x hy))
  have hCopen : IsOpen C := by
    rw [hCeq]
    exact hTopen.connectedComponentIn
  have hSclosed : IsClosed S := isClosed_le hf continuous_const
  have hCclosed : IsClosed C := by
    change IsClosed (connectedComponentIn S x)
    rw [connectedComponentIn_eq_image hxS]
    exact hSclosed.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hCclopen : IsClopen C := ⟨hCclosed, hCopen⟩
  rcases isClopen_iff.mp hCclopen with hCempty | hCuniv
  · rw [hCempty] at hxC
    exact hxC
  · obtain ⟨y, hy⟩ := hgt
    have hyC : y ∈ C := by
      rw [hCuniv]
      exact mem_univ y
    exact (not_lt_of_ge (hCS hyC)) hy

end DifferentialGeometry.Topology
