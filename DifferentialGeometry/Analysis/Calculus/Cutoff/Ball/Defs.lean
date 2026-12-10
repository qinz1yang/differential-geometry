module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open Set
open scoped ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E]

def ballCutoffArgument (center : E) (r R : ℝ) (x : E) : ℝ :=
  1 + (‖x - center‖ ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2)

def ballCutoff (center : E) (r R : ℝ) (x : E) : ℝ :=
  Calculus.Cutoff.Profile.value (ballCutoffArgument center r R x)

def ballCutoffArgumentFDeriv [InnerProductSpace ℝ E]
    (center : E) (r R : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (R ^ 2 - r ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (x - center))

def ballCutoffArgumentFDeriv2 [InnerProductSpace ℝ E]
    (r R : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (R ^ 2 - r ^ 2)⁻¹ •
    ((2 : ℕ) • (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ))

def ballCutoffFDeriv [InnerProductSpace ℝ E]
    (center : E) (r R : ℝ) (x : E) : E →L[ℝ] ℝ :=
  deriv Calculus.Cutoff.Profile.value (ballCutoffArgument center r R x) •
    ballCutoffArgumentFDeriv center r R x

def ballCutoffFDeriv2 [InnerProductSpace ℝ E]
    (center : E) (r R : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  deriv Calculus.Cutoff.Profile.value (ballCutoffArgument center r R x) •
      ballCutoffArgumentFDeriv2 r R +
    (deriv (deriv Calculus.Cutoff.Profile.value) (ballCutoffArgument center r R x) •
        ballCutoffArgumentFDeriv center r R x).smulRight
      (ballCutoffArgumentFDeriv center r R x)

def ballCutoffFDerivBound (r R : ℝ) : ℝ :=
  Calculus.Cutoff.Profile.derivBound * (2 * R / (R ^ 2 - r ^ 2))

def ballCutoffFDeriv2Bound (r R : ℝ) : ℝ :=
  Calculus.Cutoff.Profile.derivBound *
    (2 / (R ^ 2 - r ^ 2) + (2 * R / (R ^ 2 - r ^ 2)) ^ 2)

end DifferentialGeometry.Analysis

end
