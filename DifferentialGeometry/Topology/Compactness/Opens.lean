module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sets.Opens

@[expose] public section

set_option autoImplicit false

open Set

universe u

namespace DifferentialGeometry.Topology

theorem isCompact_preimage_top {B : Type u} [TopologicalSpace B] {C : Set B} (hC : IsCompact C) :
    IsCompact (Subtype.val ⁻¹' C : Set (⊤ : TopologicalSpace.Opens B)) := by
  refine _root_.Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  rw [image_preimage_eq_of_subset]
  · exact hC
  · exact fun c _ => ⟨⟨c, TopologicalSpace.Opens.mem_top c⟩, rfl⟩

end DifferentialGeometry.Topology
