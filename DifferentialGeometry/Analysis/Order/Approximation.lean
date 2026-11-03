module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Order

theorem le_of_forall_epsilon_le_of_dense {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (S : Set β) (a : ℝ) (hmin : ∀ v ∈ S, a ≤ g v)
    (hdense : ∀ v : α, ∀ ε > 0, ∃ w ∈ S, g w ≤ f v + ε) :
    ∀ v : α, a ≤ f v := by
  intro v
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw, hle⟩ := hdense v ε hε
  exact (hmin w hw).trans hle

end DifferentialGeometry.Analysis.Order
