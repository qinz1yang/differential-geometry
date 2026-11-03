module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

theorem sq_mul_le_of_le_div_mul_of_le_mul {δ rho : ℝ → ℝ} {C ε t u : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hδ0 : 0 < δ u) (hδ1 : δ u ≤ 1)
    (hδ : δ u ≤ ε / C) (hrho0 : 0 ≤ rho u) (hrhot : 0 < rho t)
    (hrho : rho u ≤ C * rho t) : δ u ^ 2 * rho u ≤ ε * rho t := by
  have hCt : 0 < C * rho t := mul_pos hC hrhot
  have hsq : δ u ^ 2 ≤ δ u := by nlinarith
  calc
    δ u ^ 2 * rho u ≤ δ u * rho u :=
      mul_le_mul_of_nonneg_right hsq hrho0
    _ ≤ δ u * (C * rho t) :=
      mul_le_mul_of_nonneg_left hrho hδ0.le
    _ ≤ (ε / C) * (C * rho t) :=
      mul_le_mul_of_nonneg_right hδ hCt.le
    _ = ε * rho t := by field_simp

end DifferentialGeometry
