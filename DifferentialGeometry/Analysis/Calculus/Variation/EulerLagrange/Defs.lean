module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Calculus.Variation.EulerLagrange

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace Real X] [CompleteSpace X]
variable {T : Real}

def sameTimeEnds (u : Parabolic.TimeSobolev.timeH1 X T) : Set (Parabolic.TimeSobolev.timeH1 X T) :=
  {v | v.initial = u.initial ∧ v.toFun T = u.toFun T}

noncomputable def coeffForce
    (DB : X →L[Real] (X →L[Real] X)) (p : X) : X :=
  (InnerProductSpace.toDual Real X).symm
    ((innerSL Real p).comp ((ContinuousLinearMap.apply Real X p).comp DB))

def timeCoeffAction
    (B : Real → X → X →L[Real] X) (u : Parabolic.TimeSobolev.timeH1 X T) : Real :=
  ∫ t in (0 : Real)..T,
    inner Real (B t (u.toFun t) (u.deriv t)) (u.deriv t)

def coeffLineLag
    (B : Real → X → X →L[Real] X) (u v : Parabolic.TimeSobolev.timeH1 X T)
    (c t : Real) : Real :=
  inner Real
    (B t (u.toFun t + c • v.toFun t) (u.deriv t + c • v.deriv t))
    (u.deriv t + c • v.deriv t)

def coeffLineDeriv
    (B : Real → X → X →L[Real] X)
    (DB : Real → X → X →L[Real] (X →L[Real] X))
    (u v : Parabolic.TimeSobolev.timeH1 X T) (c t : Real) : Real :=
  inner Real
      (coeffForce (DB t (u.toFun t + c • v.toFun t))
        (u.deriv t + c • v.deriv t))
      (v.toFun t) +
    2 * inner Real
      (B t (u.toFun t + c • v.toFun t)
        (u.deriv t + c • v.deriv t))
      (v.deriv t)
end DifferentialGeometry.Analysis.Calculus.Variation.EulerLagrange

end
