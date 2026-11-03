module

public import Mathlib.Topology.Maps.Basic

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem frontier_image_eq_image_frontier_of_isOpenEmbedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : X → Y} (hj : Topology.IsOpenEmbedding j) {s : Set X}
    (hs : IsClosed s) (hjs : IsClosed (j '' s)) :
    frontier (j '' s) = j '' frontier s := by
  have hinterior : interior (j '' s) = j '' interior s := by
    refine Subset.antisymm ?_ (hj.isOpenMap.image_interior_subset s)
    intro x hx
    obtain ⟨a, -, rfl⟩ := interior_subset hx
    refine ⟨a, ?_, rfl⟩
    rw [mem_interior]
    refine ⟨j ⁻¹' interior (j '' s), ?_, isOpen_interior.preimage hj.continuous, hx⟩
    intro y hy
    obtain ⟨y', hy', hyy⟩ := interior_subset hy
    rw [← hj.injective hyy]
    exact hy'
  rw [frontier, frontier, hjs.closure_eq, hs.closure_eq, hinterior]
  exact (image_sdiff hj.injective s (interior s)).symm

end DifferentialGeometry.Topology
