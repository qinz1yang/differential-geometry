module

public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring
public import Batteries.Tactic.Lint.Frontend
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem two_mul_max_lt_mul_max
    {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {A C R Q s : α}
    (hs : 0 < s) (hR : 0 < R) (hRQ : R ≤ Q)
    (hC : 2 * C < s) (hA : 2 * A < s ^ 2) :
    2 * max A (C * R) < s * max s Q := by
  rw [mul_max_of_nonneg A (C * R) (by norm_num : (0 : α) ≤ 2)]
  refine max_lt ?_ ?_
  · have hsq : s ^ 2 ≤ s * max s Q := by
      have h := mul_le_mul_of_nonneg_left (le_max_left s Q) hs.le
      simpa [pow_two] using h
    linarith
  · have h1 : 2 * (C * R) = (2 * C) * R := by ring
    have h2 : (2 * C) * R < s * R := mul_lt_mul_of_pos_right hC hR
    have h3 : s * R ≤ s * Q := mul_le_mul_of_nonneg_left hRQ hs.le
    have h4 : s * Q ≤ s * max s Q :=
      mul_le_mul_of_nonneg_left (le_max_right s Q) hs.le
    linarith

end DifferentialGeometry.Analysis
