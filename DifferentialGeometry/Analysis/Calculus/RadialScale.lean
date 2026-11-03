module

public import Mathlib.Analysis.Calculus.FDeriv.Norm

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

def radialScale (H : ℝ → ℝ) (z : ℂ) : ℂ := (H ‖z‖)⁻¹ • z

theorem radialScale_apply (H : ℝ → ℝ) (z : ℂ) :
    radialScale H z = (H ‖z‖)⁻¹ • z := rfl

end DifferentialGeometry
