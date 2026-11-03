module

public import Mathlib.Topology.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem eventually_eq_of_mem_finite_disjoint_cover {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι : Type*} [Finite ι] {F : ι → Set X} (hF : ∀ i, IsCompact (F i))
    (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    {J : Set X} (hJmem : ∃ i, J = F i) {x : X} (hx : x ∈ J) :
    ∀ᶠ y in 𝓝 x, y ∈ ⋃ i, F i ↔ y ∈ J := by
  obtain ⟨k, rfl⟩ := hJmem
  classical
  let V : Set X := ⋃ j ∈ {j | j ≠ k}, F j
  have hV : IsClosed V :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (hF j).isClosed
  have hxV : x ∉ V := by
    intro h
    obtain ⟨j, hjk, hxj⟩ := mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (hdis hjk) hxj hx
  filter_upwards [hV.isOpen_compl.mem_nhds hxV] with y hy
  constructor
  · intro hyU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyU
    by_cases hik : i = k
    · exact hik ▸ hi
    · exact absurd (mem_iUnion₂.mpr ⟨i, hik, hi⟩) hy
  · intro hyJ
    exact mem_iUnion.mpr ⟨k, hyJ⟩

end DifferentialGeometry.Topology
