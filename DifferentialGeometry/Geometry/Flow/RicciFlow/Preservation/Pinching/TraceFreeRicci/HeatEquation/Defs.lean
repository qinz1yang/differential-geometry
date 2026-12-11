module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import DifferentialGeometry.Analysis.TimeInterval.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

variable {M : Type*}

def scalarCurvatureSqLaplacian
    (scalar scalarLap gradScalarNormSq : Real -> M -> Real) :
    Real -> M -> Real :=
  fun t x => 2 * scalar t x * scalarLap t x + 2 * gradScalarNormSq t x

def traceFreeRicciNormSqLaplacian
    (scalar scalarLap gradScalarNormSq ricciNormLap : Real -> M -> Real) :
    Real -> M -> Real :=
  fun t x => ricciNormLap t x -
    scalarCurvatureSqLaplacian scalar scalarLap gradScalarNormSq t x / 3

def ScalarCurvatureSqHeatEquationOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (scalar scalarCurvatureSqLaplacian gradScalarNormSq ricciNormSq : Real -> M -> Real) :
    Prop :=
  ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => scalar s x ^ 2)
      (scalarCurvatureSqLaplacian (t : Real) x +
        (-2 * gradScalarNormSq (t : Real) x +
          4 * scalar (t : Real) x * ricciNormSq (t : Real) x))
      D.carrier
      (t : Real)

def TraceFreeRicciNormSqHeatEquationOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (tfNormSq traceFreeRicciNormSqLaplacian nablaRicNormSq gradScalarNormSq
      scalar ricciNormSq Q : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
    scalar (t : Real) x ≠ 0 ->
    HasDerivWithinAt
      (fun s : Real => tfNormSq s x)
      (traceFreeRicciNormSqLaplacian (t : Real) x +
        (-2 * nablaRicNormSq (t : Real) x +
          ((2 : Real) / 3) * gradScalarNormSq (t : Real) x +
          (4 * ricciNormSq (t : Real) x * tfNormSq (t : Real) x -
            2 * Q (t : Real) x) / scalar (t : Real) x))
      D.carrier
      (t : Real)

end DifferentialGeometry.RicciFlow
