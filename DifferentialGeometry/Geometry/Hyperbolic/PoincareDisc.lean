module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic

theorem height_identity_inf (a r X Y : ℝ) (hr : r ^ 2 = X ^ 2 + Y ^ 2) (hr1 : r < 1)
    (hrX : 0 < r + X) :
    a * (1 + r) / (1 - r) - a * (1 - r ^ 2) / ((1 - X) ^ 2 + Y ^ 2) =
      2 * a * (1 - r ^ 2) * Y ^ 2 / ((r + X) * (1 - r) ^ 2 * ((1 - X) ^ 2 + Y ^ 2)) := by
  have h1 : 0 < 1 - r := by linarith
  have hX : X < 1 := by nlinarith [sq_nonneg Y]
  have hN : 0 < (1 - X) ^ 2 + Y ^ 2 := by
    have : 0 < (1 - X) ^ 2 := by nlinarith
    positivity
  rw [div_sub_div _ _ h1.ne' hN.ne', div_eq_div_iff (by positivity) (by positivity)]
  have hY : Y ^ 2 = (r - X) * (r + X) := by nlinarith
  rw [hY]
  ring_nf

theorem height_identity_zero (r X Y : ℝ) (hr : r ^ 2 = X ^ 2 + Y ^ 2) (hr1 : r < 1)
    (hrX : 0 < r + X) :
    (1 + r) / (1 - r) * (((1 - X) ^ 2 + Y ^ 2) / (1 - r ^ 2)) - 1 =
      2 * Y ^ 2 / ((r + X) * (1 - r) ^ 2) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 1 + r := by nlinarith [sq_nonneg X, sq_nonneg Y]
  have h3 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  rw [h3]
  field_simp
  have hY : Y ^ 2 = (r - X) * (r + X) := by nlinarith
  rw [hY]
  ring_nf

end DifferentialGeometry.Geometry.Hyperbolic
