module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option autoImplicit false

open Multiplicative

namespace DifferentialGeometry.Algebra.Group

theorem ofAdd_one_ne_one {p : ℕ} (hp : 2 ≤ p) : (ofAdd 1 : Multiplicative (ZMod p)) ≠ 1 := by
  have : Fact (1 < p) := ⟨hp⟩
  simp

end DifferentialGeometry.Algebra.Group
