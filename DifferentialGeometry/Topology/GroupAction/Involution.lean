module

public import Mathlib.Data.Set.Operations
public import Mathlib.Topology.ContinuousOn

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem mapsTo_inter_preimage_of_involutive {X : Type*} {U W : Set X} {r : X → X}
    (hinv : ∀ z ∈ U, r (r z) = z) (hWU : W ⊆ U) :
    MapsTo r (W ∩ r ⁻¹' W) (W ∩ r ⁻¹' W) := by
  intro z hz
  refine ⟨hz.2, ?_⟩
  change r (r z) ∈ W
  rw [hinv z (hWU hz.1)]
  exact hz.1

theorem mem_inter_preimage_of_fixed {X : Type*} {W : Set X} {r : X → X} {z : X}
    (hz : z ∈ W) (hrz : r z = z) : z ∈ W ∩ r ⁻¹' W := by
  refine ⟨hz, ?_⟩
  change r z ∈ W
  rw [hrz]
  exact hz


theorem isOpen_inter_preimage_of_involutive {X : Type*} [TopologicalSpace X] {U W : Set X}
    {r : X → X} (_hU : IsOpen U) (hr : ContinuousOn r U) (hinv : ∀ z ∈ U, r (r z) = z)
    (hW : IsOpen W) (hWU : W ⊆ U) :
    IsOpen (W ∩ r ⁻¹' W) ∧ MapsTo r (W ∩ r ⁻¹' W) (W ∩ r ⁻¹' W) ∧
      (∀ z ∈ W, r z = z → z ∈ W ∩ r ⁻¹' W) := by
  refine ⟨ContinuousOn.isOpen_inter_preimage (hr.mono hWU) hW hW,
    mapsTo_inter_preimage_of_involutive hinv hWU, ?_⟩
  intro z hz hrz
  exact mem_inter_preimage_of_fixed hz hrz

end DifferentialGeometry.Topology
