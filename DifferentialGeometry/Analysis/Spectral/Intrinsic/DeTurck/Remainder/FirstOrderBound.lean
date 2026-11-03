module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

theorem nonlinear_secondOrder_remainder_h1_bound
    {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : X → Y) (R0 : Y) (A2 A1 : X → Y)
    (n3 n2 : X → ℝ)
    (hdecomp : ∀ T, R T - R0 = A2 T + A1 T)
    {C2 C1 : ℝ}
    (h2 : ∀ T, ‖A2 T‖ ≤ C2 * n3 T)
    (h1 : ∀ T, ‖A1 T‖ ≤ C1 * n2 T) :
    ∀ T, ‖R T - R0‖ ≤ C2 * n3 T + C1 * n2 T := by
  intro T
  rw [hdecomp T]
  exact (norm_add_le _ _).trans (add_le_add (h2 T) (h1 T))

theorem nonlinear_secondOrder_remainder_h1_bound_at
    {X Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : X → Y) (R0 : Y) (A2 A1 : X → Y)
    (n3 n2 : X → ℝ) (T : X)
    (hdecomp : R T - R0 = A2 T + A1 T)
    {C2 C1 : ℝ}
    (h2 : ‖A2 T‖ ≤ C2 * n3 T)
    (h1 : ‖A1 T‖ ≤ C1 * n2 T) :
    ‖R T - R0‖ ≤ C2 * n3 T + C1 * n2 T := by
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

end DifferentialGeometry.Analysis.Spectral
