module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem lt_of_le_inv_mul_dichotomy {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {θ M si se ai ae : K} (hθ : 0 < θ) (hsi : 0 < si) (hse : 0 < se)
    (haei : ae ≤ ai) (hai : ai ≤ θ / si) (hMi : M < si)
    (hMe : ae ≤ θ / se → M < se) : M < se := by
  by_cases h : ae ≤ θ / se
  · exact hMe h
  · have h1 : θ / se < θ / si := (not_le.mp h).trans_le (haei.trans hai)
    have h3 : si < se := by
      have h1' : θ * si < θ * se := (div_lt_div_iff₀ hse hsi).mp h1
      exact lt_of_mul_lt_mul_left h1' hθ.le
    exact hMi.trans h3

end DifferentialGeometry
