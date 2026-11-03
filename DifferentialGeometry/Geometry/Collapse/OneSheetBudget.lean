module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse

theorem one_sheet_proximity_budget {Ω e ε S R rx : ℝ} (hΩ : 1 ≤ Ω) (hS : 0 < S) (hR : 0 < R)
    (he : e ≤ S / 1000) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (1000 * (Ω + 1)))
    (hrx : 9 / 20 * S * R ≤ rx) :
    (2 * e + 25 / 12 * (1 + Ω) * ε * S) * R < S * R / 100 ∧ S * R / 100 < rx / 4 ∧
      ε < 1 / (2 * Ω) := by
  have hΩ1 : 0 < Ω + 1 := by linarith
  have hεΩ : ε * (Ω + 1) ≤ 1 / 1000 := by
    rw [le_div_iff₀ (by positivity)] at hε
    nlinarith
  have h1 : 25 / 12 * (1 + Ω) * ε * S ≤ 25 / 12 * S / 1000 := by nlinarith
  refine ⟨?_, by nlinarith, ?_⟩
  · have : 2 * e + 25 / 12 * (1 + Ω) * ε * S < S / 100 := by nlinarith
    nlinarith
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith

end DifferentialGeometry.Geometry.Collapse
