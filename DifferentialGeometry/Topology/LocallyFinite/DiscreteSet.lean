module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Separation.Basic

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem isOpen_compl_and_countable_of_finite_inter_compact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] [T1Space X] {B : Set X}
    (hB : ∀ K : Set X, IsCompact K → (B ∩ K).Finite) :
    IsOpen Bᶜ ∧ B.Countable := by
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    have hfin := hB K hK
    have hcl : IsClosed (B ∩ K) := hfin.isClosed
    have hxnot : x ∉ B ∩ K := fun h => hx h.1
    have hnhds : interior K \ (B ∩ K) ∈ 𝓝 x :=
      (isOpen_interior.sdiff hcl).mem_nhds
        ⟨mem_interior_iff_mem_nhds.mpr hKx, hxnot⟩
    refine Filter.mem_of_superset hnhds ?_
    intro y hy hyB
    exact hy.2 ⟨hyB, interior_subset hy.1⟩
  · obtain ⟨K, hK, hcover⟩ := SigmaCompactSpace.exists_compact_covering (X := X)
    refine Countable.mono ?_ (countable_iUnion fun n => (hB (K n) (hK n)).countable)
    intro x hx
    have hxuniv : x ∈ ⋃ n, K n := by rw [hcover]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxuniv
    exact mem_iUnion.mpr ⟨n, hx, hn⟩

end DifferentialGeometry.Topology
