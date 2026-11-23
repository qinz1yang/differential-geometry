module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Maps.Basic

public section

open Set

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem IsOpenEmbedding.isConnected_preimage_iff (hf : IsOpenEmbedding f) {K : Set Y}
    (hK : K ⊆ range f) : IsConnected (f ⁻¹' K) ↔ IsConnected K := by
  constructor
  · intro h
    rw [← image_preimage_eq_of_subset hK]
    exact h.image f hf.continuous.continuousOn
  · intro h
    exact h.preimage_of_isOpenMap hf.injective hf.isOpenMap hK

end Topology
