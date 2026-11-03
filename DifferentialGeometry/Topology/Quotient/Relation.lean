module

public import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem eq_of_eqvGen_of_no_relation {X : Type*} {r : X → X → Prop} {x y : X}
    (hl : ∀ z, ¬ r x z) (hr : ∀ z, ¬ r z x) (h : Relation.EqvGen r x y) : x = y := by
  have hm : ∀ {a b : X}, Relation.EqvGen r a b → (a = x ↔ b = x) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      constructor
      · intro ha
        subst a
        exact (hl b hab).elim
      · intro hb
        subst b
        exact (hr a hab).elim
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ihab ihbc => exact ihab.trans ihbc
  exact ((hm h).mp rfl).symm

end DifferentialGeometry.Topology
