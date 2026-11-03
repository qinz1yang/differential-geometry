module

public import Mathlib.Topology.Closure

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem false_of_isOpen_inter_subset_of_mem_closure_interior
    {X : Type*} [TopologicalSpace X] {O W V K : Set X} {x : X}
    (hO : IsOpen O) (hxO : x ∈ O) (hxV : x ∈ closure (interior V))
    (hOW : O ∩ V ⊆ W) (hWV : W ∩ V ⊆ K) (hK : interior K = ∅) : False := by
  obtain ⟨y, hyO, hyV⟩ := mem_closure_iff.mp hxV O hO hxO
  have hsub : O ∩ interior V ⊆ K := fun z hz =>
    hWV ⟨hOW ⟨hz.1, interior_subset hz.2⟩, interior_subset hz.2⟩
  have hyK : y ∈ interior K :=
    interior_maximal hsub (hO.inter isOpen_interior) ⟨hyO, hyV⟩
  rw [hK] at hyK
  exact hyK

end DifferentialGeometry.Topology
