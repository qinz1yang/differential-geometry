module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace DifferentialGeometry.Topology

theorem eq_of_add_eq_of_le_of_add_le {a b c x y : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : a = b + c) (hb : b ≤ x) (hc : c ≤ y) (hxy : x + y ≤ a) :
    b = x ∧ c = y := by
  have hb_le : b ≤ a := by
    rw [h]
    calc b = b + 0 := by rw [add_zero]
      _ ≤ b + c := add_le_add_right (zero_le) b
  have hc_le : c ≤ a := by
    rw [h]
    calc c = 0 + c := by rw [zero_add]
      _ ≤ b + c := add_le_add_left (zero_le) c
  have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top ha hb_le
  have hc_top : c ≠ ⊤ := ne_top_of_le_ne_top ha hc_le
  have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top ha (by
    calc x = x + 0 := by rw [add_zero]
      _ ≤ x + y := add_le_add_right (zero_le) x
      _ ≤ a := hxy)
  have hy_top : y ≠ ⊤ := ne_top_of_le_ne_top ha (by
    calc y = 0 + y := by rw [zero_add]
      _ ≤ x + y := add_le_add_left (zero_le) y
      _ ≤ a := hxy)
  have hsum_le : b + c ≤ x + y := add_le_add hb hc
  have hsum_ge : x + y ≤ b + c := by simpa only [h] using hxy
  have hsum : b + c = x + y := le_antisymm hsum_le hsum_ge
  have hreal : b.toReal + c.toReal = x.toReal + y.toReal := by
    rw [← ENNReal.toReal_add hb_top hc_top, ← ENNReal.toReal_add hx_top hy_top, hsum]
  have hbx : b.toReal ≤ x.toReal := (ENNReal.toReal_le_toReal hb_top hx_top).mpr hb
  have hcy : c.toReal ≤ y.toReal := (ENNReal.toReal_le_toReal hc_top hy_top).mpr hc
  constructor
  · exact (ENNReal.toReal_eq_toReal_iff' hb_top hx_top).mp (by nlinarith)
  · exact (ENNReal.toReal_eq_toReal_iff' hc_top hy_top).mp (by nlinarith)

end DifferentialGeometry.Topology
