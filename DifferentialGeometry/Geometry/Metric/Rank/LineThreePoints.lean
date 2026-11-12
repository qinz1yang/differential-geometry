module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

theorem not_three_points_on_line {s e a b c : ℝ} (hse : s + e < 2 * (s - e))
    (hab₁ : s - e ≤ |a - b|) (hab₂ : |a - b| ≤ s + e)
    (hbc₁ : s - e ≤ |b - c|) (hbc₂ : |b - c| ≤ s + e)
    (hac₁ : s - e ≤ |a - c|) (hac₂ : |a - c| ≤ s + e) : False := by
  have h1 := abs_le.mp hab₂
  have h2 := abs_le.mp hbc₂
  have h3 := abs_le.mp hac₂
  rcases le_abs'.mp hab₁ with h4 | h4 <;> rcases le_abs'.mp hbc₁ with h5 | h5 <;>
    rcases le_abs'.mp hac₁ with h6 | h6 <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end DifferentialGeometry.MetricGeometry
