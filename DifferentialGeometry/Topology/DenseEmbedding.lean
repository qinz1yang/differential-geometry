module

public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false
open Set Filter Topology
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [WeaklyLocallyCompactSpace X] [T2Space Y] {f : X → Y}

theorem IsDenseInducing.isOpen_range (hf : IsDenseInducing f) : IsOpen (range f) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, rfl⟩
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have h := hf.closure_image_mem_nhds hxK
  rw [(hK.image hf.continuous).isClosed.closure_eq] at h
  exact mem_of_superset h (image_subset_range _ _)

theorem IsDenseEmbedding.isOpenEmbedding (hf : IsDenseEmbedding f) : IsOpenEmbedding f :=
  ⟨hf.isEmbedding, hf.isDenseInducing.isOpen_range⟩

namespace DifferentialGeometry.Topology

theorem not_mem_open_of_disjoint_dense {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {S : Set A} (hS : Dense S) {f : A → Z} (hf : Continuous f) {U : Set Z} (hU : IsOpen U)
    (hd : Disjoint U (f '' S)) (a : A) : f a ∉ U := by
  intro ha
  obtain ⟨x, hxU, hxS⟩ := hS.inter_open_nonempty (f ⁻¹' U) (hU.preimage hf) ⟨a, ha⟩
  exact Set.disjoint_left.mp hd hxU ⟨x, hxS, rfl⟩

end DifferentialGeometry.Topology
