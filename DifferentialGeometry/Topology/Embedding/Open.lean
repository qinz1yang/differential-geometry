module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Maps.Basic

@[expose] public section

open Set

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem IsOpenEmbedding.isCompact_preimage_iff (hf : IsOpenEmbedding f) {K : Set Y}
    (hK : K ⊆ range f) : IsCompact (f ⁻¹' K) ↔ IsCompact K :=
  hf.isInducing.isCompact_preimage_iff hK

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem IsOpenEmbedding.image_preimage {K : Set Y}
    (hK : K ⊆ range f) : f '' (f ⁻¹' K) = K :=
  image_preimage_eq_of_subset hK

theorem IsOpenEmbedding.isConnected_preimage_iff (hf : IsOpenEmbedding f) {K : Set Y}
    (hK : K ⊆ range f) : IsConnected (f ⁻¹' K) ↔ IsConnected K := by
  constructor
  · intro h
    rw [← image_preimage_eq_of_subset hK]
    exact h.image f hf.continuous.continuousOn
  · intro h
    exact h.preimage_of_isOpenMap hf.injective hf.isOpenMap hK

theorem IsOpenEmbedding.preimage_interior (hf : IsOpenEmbedding f) (K : Set Y) :
    f ⁻¹' interior K = interior (f ⁻¹' K) :=
  hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous K

end Topology
