module

public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval

public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem subtypeVal_mem_interior_preimage_iff {Y : Type*} [TopologicalSpace Y] {O : Set Y}
    (hO : IsOpen O) {S A : Set Y} {p : O} :
    (p : Y) ∈ Subtype.val '' interior (Subtype.val ⁻¹' A : Set S) ↔
      p ∈ Subtype.val '' interior
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set O) : Set (Subtype.val ⁻¹' S : Set O)) := by
  rw [mem_image_interior_preimage_val_iff, mem_image_interior_preimage_val_iff]
  constructor
  · rintro ⟨hpS, O', hO', hpO', hO'A⟩
    exact ⟨hpS, Subtype.val ⁻¹' O', hO'.preimage continuous_subtype_val, hpO',
      fun q hq => hO'A ⟨hq.1, hq.2⟩⟩
  · rintro ⟨hpS, O'', hO'', hpO'', hO''A⟩
    refine ⟨hpS, Subtype.val '' O'', hO.isOpenMap_subtype_val _ hO'', ⟨p, hpO'', rfl⟩, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, hqS⟩
    exact hO''A ⟨hq, hqS⟩

end DifferentialGeometry.Topology
