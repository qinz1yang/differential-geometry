import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.Basic
import DifferentialGeometry.Analysis.Calculus.Variations.EulerLagrange

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

def timeQuadPot
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (P : timeH1 X T → ℝ) (u : timeH1 X T) : ℝ :=
  timeQuad A hA C hC u.deriv + P u

theorem timeQuad_weak_euler
    (hT : 0 ≤ T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (P : timeH1 X T → ℝ) (u : timeH1 X T) (F : timeL2 X T)
    (hP : HasFDerivAt P
      ((innerSL ℝ F).comp (timeH1.toTimeL2 X T)) u)
    (hmin : IsLocalMinOn (timeQuadPot A hA C hC P) (sameTimeEnds u) u)
    (v : timeH1 X T) (hv0 : v.initial = 0) (hvT : v.toFun T = 0) :
    2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
      inner ℝ F v.toFunL2 = 0 := by
  exact DifferentialGeometry.Analysis.Calculus.Variations.weak_eulerLagrange_of_isLocalMin
    hT A hA C hC hself P u F hP hmin v hv0 hvT

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
