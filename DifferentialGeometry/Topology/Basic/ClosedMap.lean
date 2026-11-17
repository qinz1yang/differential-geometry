module

public import Mathlib.Topology.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem continuousOn_of_isClosedMap_of_leftInverse {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} {g : β → α} {s : Set β} (hf : IsClosedMap f)
    (hfg : ∀ x ∈ s, f (g x) = x) (hgf : ∀ y, f y ∈ s → g (f y) = y) : ContinuousOn g s := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' t, hf t ht, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hx, hxs⟩
    exact ⟨⟨g x, hx, hfg x hxs⟩, hxs⟩
  · rintro ⟨⟨y, hy, rfl⟩, hxs⟩
    refine ⟨?_, hxs⟩
    rw [hgf y hxs]
    exact hy

end DifferentialGeometry.Topology
