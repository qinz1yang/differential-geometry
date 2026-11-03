module

public import Mathlib.Basic.ENNReal.Real

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Order

open scoped ENNReal

theorem forall_of_forall_two_mul_scale {dO dp dw dσ : ℝ≥0∞} {Lp Dd Ls s : ℝ}
    (hLp : 0 ≤ Lp) (hDd : 0 ≤ Dd) (hs : 0 ≤ s) (hgap : Lp + Dd ≤ Ls)
    (htri : dO ≤ dp + dw) (hp : dp ≤ dσ + ENNReal.ofReal (Lp / s))
    (hw : dw ≤ ENNReal.ofReal (Dd / s)) :
    dO ≤ dσ + ENNReal.ofReal (Ls / s) := by
  calc dO ≤ dp + dw := htri
    _ ≤ (dσ + ENNReal.ofReal (Lp / s)) + ENNReal.ofReal (Dd / s) := add_le_add hp hw
    _ = dσ + ENNReal.ofReal (Lp / s + Dd / s) := by
        rw [add_assoc, ENNReal.ofReal_add (div_nonneg hLp hs) (div_nonneg hDd hs)]
    _ ≤ dσ + ENNReal.ofReal (Ls / s) := by
        refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
        rw [← add_div]
        exact div_le_div_of_nonneg_right hgap hs

end DifferentialGeometry.Analysis.Order
