module

public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem IsLocalHomeomorphOn.isOpen_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (hf : IsLocalHomeomorphOn f s) (hs : IsOpen s) :
    IsOpen (f '' s) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, hxe, hfe⟩ := hf x hx
  refine ⟨e '' (e.source ∩ s), ?_, e.isOpen_image_source_inter hs, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, by rw [hfe]⟩
  · exact ⟨x, ⟨hxe, hx⟩, by rw [hfe]⟩

end DifferentialGeometry.Topology
