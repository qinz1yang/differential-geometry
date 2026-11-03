module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Algebra.Notation

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Calculus

theorem antitoneOn_inv_sq {α : Type*} [LinearOrder α] {s : Set α} {f : α → ℝ}
    (hf : AntitoneOn f s) (hpos : ∀ x ∈ s, 0 < f x) :
    MonotoneOn (fun x => (f x ^ 2)⁻¹) s := by
  intro a ha b hb hab
  exact inv_anti₀ (pow_pos (hpos b hb) 2)
    (pow_le_pow_left₀ (hpos b hb).le (hf ha hb hab) 2)

end DifferentialGeometry.Analysis.Calculus
