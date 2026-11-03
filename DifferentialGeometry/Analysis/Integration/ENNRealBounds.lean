module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

open scoped ENNReal

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Integration.ENNReal

theorem add_le_add_ofReal_div_of_add_le {x y e : ℝ≥0∞} {a b c s : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a / s) (hb : 0 ≤ b / s) (habc : a + b ≤ c)
    (hx : x ≤ e + ENNReal.ofReal (a / s)) (hy : y ≤ ENNReal.ofReal (b / s)) :
    x + y ≤ e + ENNReal.ofReal (c / s) := by
  calc x + y ≤ e + ENNReal.ofReal (a / s) + ENNReal.ofReal (b / s) := add_le_add hx hy
    _ = e + ENNReal.ofReal (a / s + b / s) := by rw [add_assoc, ENNReal.ofReal_add ha hb]
    _ ≤ e + ENNReal.ofReal (c / s) := add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (by rw [← add_div]; exact div_le_div_of_nonneg_right habc hs))

end DifferentialGeometry.Analysis.Integration.ENNReal
