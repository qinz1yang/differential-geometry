module

public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Ineq
public import Batteries.Tactic.Lint.Frontend
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem separation_constants_of_young_window {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {θ η R s Q c age : K} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 < s) (hQ : 0 < Q)
    (hη : 4 * Q * η ≤ 1) (hηc : θ * η ≤ c / Q) (hage : age ≤ θ / s)
    (hSN : age ≤ 1 / s → R < η * s) :
    θ * R ≤ c / Q * s ∧ 4 * Q * R < s := by
  have hage' : age ≤ 1 / s := hage.trans (div_le_div_of_nonneg_right hθ1 hs.le)
  have hR := hSN hage'
  constructor
  · calc θ * R ≤ θ * (η * s) := mul_le_mul_of_nonneg_left hR.le hθ.le
      _ = θ * η * s := by ring
      _ ≤ c / Q * s := mul_le_mul_of_nonneg_right hηc hs.le
  · have h4Q : 0 < 4 * Q := by nlinarith
    have h1 : 4 * Q * R < 4 * Q * (η * s) := mul_lt_mul_of_pos_left hR h4Q
    have h2 : 4 * Q * (η * s) ≤ s := by
      have h3 := mul_le_mul_of_nonneg_right hη hs.le
      calc 4 * Q * (η * s) = 4 * Q * η * s := by ring
        _ ≤ 1 * s := h3
        _ = s := one_mul s
    exact h1.trans_le h2

end DifferentialGeometry
