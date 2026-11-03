module

public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Defs

@[expose] public section

namespace DifferentialGeometry.Analysis.Calculus.CalculusOfVariations

theorem actionValues_eq_iUnion_image2_add
    {A T : Type*} [AddCommMonoid A]
    (V : Set A) (Vup Vdown : T → Set A)
    (hrest : ∀ a ∈ V, ∃ z : T, ∃ b ∈ Vup z, ∃ d ∈ Vdown z, b + d = a)
    (hconcat : ∀ z : T, ∀ b ∈ Vup z, ∀ d ∈ Vdown z, b + d ∈ V) :
    V = ⋃ z : T, Set.image2 (fun a b : A => a + b) (Vup z) (Vdown z) := by
  ext a
  constructor
  · intro ha
    obtain ⟨z, b, hb, d, hd, rfl⟩ := hrest a ha
    exact Set.mem_iUnion.2 ⟨z, Set.mem_image2.2 ⟨b, hb, d, hd, rfl⟩⟩
  · intro ha
    obtain ⟨z, hz⟩ := Set.mem_iUnion.1 ha
    obtain ⟨b, hb, d, hd, rfl⟩ := Set.mem_image2.1 hz
    exact hconcat z b hb d hd

end DifferentialGeometry.Analysis.Calculus.CalculusOfVariations
