module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Constructions

@[expose] public section

open Set Function

namespace DifferentialGeometry.Topology

namespace IsEmbedding

variable {Y : Type*} {Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem image_connectedComponentIn {ι : Y → Z} (hι : Topology.IsEmbedding ι) {S : Set Y}
    {x : Y} (hx : x ∈ S) :
    ι '' connectedComponentIn S x = connectedComponentIn (ι '' S) (ι x) := by
  refine (hι.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm ?_
  set C' := connectedComponentIn (ι '' S) (ι x)
  have hC'S : C' ⊆ ι '' S := connectedComponentIn_subset _ _
  have hC'r : C' ⊆ range ι := hC'S.trans (image_subset_range _ _)
  have hpre : IsPreconnected (ι ⁻¹' C') := by
    rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_of_subset hC'r]
    exact isPreconnected_connectedComponentIn
  have hsub : ι ⁻¹' C' ⊆ S := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hC'S hy
    rw [← hι.injective hzy]
    exact hz
  have hxC : x ∈ ι ⁻¹' C' :=
    mem_connectedComponentIn (mem_image_of_mem ι hx)
  have h := hpre.subset_connectedComponentIn hxC hsub
  intro z hz
  obtain ⟨y, -, rfl⟩ := hC'r hz
  exact mem_image_of_mem ι (h hz)

end IsEmbedding

end DifferentialGeometry.Topology
