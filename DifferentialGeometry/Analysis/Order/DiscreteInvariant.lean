module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Defs

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem not_mem_of_reflTransGen_barrier {X : Type*}
    (R : X → X → Prop) (C0 C1 : Set X) (hsub : C1 ⊆ C0)
    (hstep : ∀ {a b}, R a b → b ∈ C0 → a ∈ C1)
    {x y : X} (hx : x ∉ C1) (hpath : Relation.ReflTransGen R x y) : y ∉ C1 := by
  induction hpath with
  | refl => exact hx
  | tail hpath hR ih =>
    intro hy
    exact ih (hstep hR (hsub hy))

end DifferentialGeometry.Analysis
