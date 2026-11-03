module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DifferentialGeometry.Analysis.Normed

theorem dist_sq_le_two_mul_add_dist_sq {E : Type*} [SeminormedAddCommGroup E]
    (a b c : E) : dist a c ^ 2 ≤ 2 * (dist a b ^ 2 + dist b c ^ 2) := by
  have htriangle : dist a c ≤ dist a b + dist b c := dist_triangle a b c
  have hsquare : dist a c ^ 2 ≤ (dist a b + dist b c) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htriangle 2
  nlinarith [sq_nonneg (dist a b - dist b c)]

end DifferentialGeometry.Analysis.Normed
