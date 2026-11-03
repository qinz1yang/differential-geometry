module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem half_mul_le_mul_add_mul_of_abs_le
    {g dg C c epsilon delta : ℝ}
    (hepsilon : 0 < epsilon)
    (hC : 0 ≤ C)
    (hdelta : delta ≤ 1 / (4 * C + 1))
    (hc0 : 0 ≤ c)
    (hc : c ≤ 2 * delta)
    (hg : 0 ≤ g)
    (hdg : |dg| ≤ C * g) :
    (epsilon / 2) * g ≤ epsilon * (g + c * dg) := by
  have hden : 0 < 4 * C + 1 := by nlinarith
  have hCdelta : C * delta ≤ 1 / 4 := by
    have h1 : C * delta ≤ C * (1 / (4 * C + 1)) :=
      mul_le_mul_of_nonneg_left hdelta hC
    have h2 : C * (1 / (4 * C + 1)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ hden]
      nlinarith
    exact h1.trans h2
  have hCc : C * c ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hc hC
    nlinarith
  have hcC : c * C ≤ 1 / 2 := by
    nlinarith
  have hcg : c * (C * g) ≤ (1 / 2) * g := by
    calc
      c * (C * g) = (c * C) * g := by ring
      _ ≤ (1 / 2) * g := mul_le_mul_of_nonneg_right hcC hg
  have hlow : -(C * g) ≤ dg := (abs_le.mp hdg).1
  have hstep : c * (-(C * g)) ≤ c * dg :=
    mul_le_mul_of_nonneg_left hlow hc0
  have hinside : (1 / 2) * g ≤ g + c * dg := by
    nlinarith
  calc
    (epsilon / 2) * g = epsilon * ((1 / 2) * g) := by ring
    _ ≤ epsilon * (g + c * dg) :=
      mul_le_mul_of_nonneg_left hinside (le_of_lt hepsilon)

end DifferentialGeometry.Analysis
