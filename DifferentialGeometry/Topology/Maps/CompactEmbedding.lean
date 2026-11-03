module

public import Mathlib.Topology.SeparatedMap

@[expose] public section

set_option autoImplicit false

open Set Filter Topology

namespace DifferentialGeometry.Topology

theorem eventually_mem_image_iff_of_isCompact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {P A B : Set X}
    (hP : IsCompact P) (hf : ContinuousOn f P) (hinj : InjOn f P)
    (hAP : A ⊆ P) (hBP : B ⊆ P) {x : X} (hx : x ∈ P)
    (hlocal : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    ∀ᶠ y in 𝓝 (f x), y ∈ f '' A ↔ y ∈ f '' B := by
  obtain ⟨O, hO, hOopen, hxO⟩ := _root_.mem_nhds_iff.mp hlocal
  have hclosed : IsClosed (f '' (P \ O)) :=
    ((hP.diff hOopen).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hxout : f x ∉ f '' (P \ O) := by
    rintro ⟨z, hz, hzx⟩
    exact hz.2 (hinj hz.1 hx hzx ▸ hxO)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hxout] with y hy
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzO : z ∈ O := by
      by_contra hzO
      exact hy ⟨z, ⟨hAP hz, hzO⟩, rfl⟩
    exact ⟨z, (hO hzO).mp hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hzO : z ∈ O := by
      by_contra hzO
      exact hy ⟨z, ⟨hBP hz, hzO⟩, rfl⟩
    exact ⟨z, (hO hzO).mpr hz, rfl⟩

end DifferentialGeometry.Topology
