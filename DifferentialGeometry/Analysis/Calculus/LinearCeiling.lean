module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem two_mul_max_lt_of_linear_ceiling {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A C R rho S : K} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hrho : 1 ≤ rho) (hR : R ≤ rho) (hS : (2 * (A + C) + 1) * rho ≤ S) :
    2 * max A (C * R) < S := by
  have h1 : A ≤ (A + C) * rho := by nlinarith
  have h2 : C * R ≤ (A + C) * rho := by nlinarith
  have hmax : max A (C * R) ≤ (A + C) * rho := max_le h1 h2
  nlinarith

end DifferentialGeometry
