module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

theorem shiftedPinchingQuadratic_nonneg
    (delta a b c : ℝ) (hdelta : delta < 1 / 3) :
    0 ≤ delta ^ 2 * (1 - 3 * delta) * ((a + b) / (1 - 3 * delta)) ^ 2 +
      (1 - delta) * ((a - b) ^ 2 + 4 * c ^ 2) := by
  have hden : 0 ≤ 1 - 3 * delta := by nlinarith
  have hone : 0 ≤ 1 - delta := by nlinarith
  have hterm1 :
      0 ≤ delta ^ 2 * (1 - 3 * delta) * ((a + b) / (1 - 3 * delta)) ^ 2 := by
    positivity
  have hterm2 : 0 ≤ (1 - delta) * ((a - b) ^ 2 + 4 * c ^ 2) := by
    positivity
  exact add_nonneg hterm1 hterm2

end DifferentialGeometry.Geometry.Curvature
