module

public import Mathlib.Data.Set.Image

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem image_eq_self_of_mem_iff {α : Type*} {f g : α → α} (hfg : ∀ y, f (g y) = y) {A : Set α}
    (h : ∀ p, f p ∈ A ↔ p ∈ A) : f '' A = A := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (h p).mpr hp
  · intro hy
    refine ⟨g y, (h _).mp ?_, hfg y⟩
    rw [hfg y]
    exact hy

end DifferentialGeometry.Topology
