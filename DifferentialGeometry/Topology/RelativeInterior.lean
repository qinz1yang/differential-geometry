module

public import Mathlib.Topology.Constructions

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

def relInterior {X : Type*} [TopologicalSpace X] (A S : Set X) : Set X :=
  Subtype.val '' interior ((Subtype.val : A → X) ⁻¹' S)

theorem relInterior_subset {X : Type*} [TopologicalSpace X] (A S : Set X) :
    relInterior A S ⊆ A ∩ S := by
  rintro _ ⟨x, hx, rfl⟩
  have hxS : x ∈ (Subtype.val : A → X) ⁻¹' S := interior_subset hx
  exact ⟨x.2, hxS⟩

theorem mem_relInterior_of_isOpen {X : Type*} [TopologicalSpace X] {A S O : Set X}
    (hO : IsOpen O) (hOS : A ∩ O ⊆ S) {x : X} (hxA : x ∈ A) (hxO : x ∈ O) :
    x ∈ relInterior A S := by
  refine ⟨⟨x, hxA⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  exact mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hxO)
    (fun y hy => hOS ⟨y.2, hy⟩)

theorem not_mem_relInterior {X : Type*} [TopologicalSpace X] {A S : Set X} {x : X}
    (h : ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∈ A ∧ y ∉ S) : x ∉ relInterior A S := by
  rintro ⟨x', hx', rfl⟩
  rw [mem_interior_iff_mem_nhds, mem_nhds_subtype] at hx'
  obtain ⟨u, hu, hus⟩ := hx'
  obtain ⟨y, hyu, hyA, hyS⟩ := h u hu
  exact hyS (hus (show (⟨y, hyA⟩ : A) ∈ Subtype.val ⁻¹' u from hyu))

theorem relInterior_empty {X : Type*} [TopologicalSpace X] (A : Set X) :
    relInterior A ∅ = ∅ :=
  eq_empty_of_subset_empty ((relInterior_subset A ∅).trans inter_subset_right)

end DifferentialGeometry.Topology
