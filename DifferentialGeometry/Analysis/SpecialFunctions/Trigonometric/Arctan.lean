module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

@[expose] public section

noncomputable section

namespace Real

theorem arctan_lt_add_of_lt_tan_add {x y z : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (hz1 : z ≤ 1) (h : x * y < 1 → z < (x + y) / (1 - x * y)) :
    Real.arctan z < Real.arctan x + Real.arctan y := by
  by_cases hxy : x * y < 1
  · rw [Real.arctan_add hxy]
    exact Real.arctan_strictMono (h hxy)
  · push Not at hxy
    have hx' : x = 1 := by nlinarith
    have hy' : y = 1 := by nlinarith
    have hz : Real.arctan z ≤ Real.arctan 1 := Real.arctan_le_arctan_iff.2 hz1
    rw [hx', hy', Real.arctan_one]
    rw [Real.arctan_one] at hz
    linarith [Real.pi_pos]

end Real

end
