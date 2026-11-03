module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Curvature

variable {M : Type*}

theorem traceFreeRicciNormSq_heatEquation_of_reactionRelation
    {D : RealTimeInterval}
    (scalar ricciNormSq ricciNormLap scalarCurvatureSqLaplacian
      traceFreeRicciNormSqLaplacian nablaRicNormSq gradScalarNormSq Q reaction :
        Real -> M -> Real)
    (hRic : ∀ (t : RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real => ricciNormSq s x)
        (ricciNormLap (t : Real) x +
          (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x))
        D.carrier
        (t : Real))
    (hSq : ∀ (t : RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real => scalar s x ^ 2)
        (scalarCurvatureSqLaplacian (t : Real) x +
          (-2 * gradScalarNormSq (t : Real) x +
            4 * scalar (t : Real) x * ricciNormSq (t : Real) x))
        D.carrier
        (t : Real))
    (hLap : ∀ (t : RealTimeInterval.RegularTime D) (x : M),
      traceFreeRicciNormSqLaplacian (t : Real) x = ricciNormLap (t : Real) x -
        scalarCurvatureSqLaplacian (t : Real) x / 3)
    (hRel : ∀ (t : Real) (x : M), scalar t x ≠ 0 ->
      4 * reaction t x - ((4 : Real) / 3) * scalar t x * ricciNormSq t x =
        (4 * ricciNormSq t x * (ricciNormSq t x - scalar t x ^ 2 / 3) -
          2 * Q t x) / scalar t x)
    (t : RealTimeInterval.RegularTime D) (x : M) (hR : scalar (t : Real) x ≠ 0) :
    HasDerivWithinAt
      (fun s : Real => ricciNormSq s x - scalar s x ^ 2 / 3)
      (traceFreeRicciNormSqLaplacian (t : Real) x +
        (-2 * nablaRicNormSq (t : Real) x +
          ((2 : Real) / 3) * gradScalarNormSq (t : Real) x +
          (4 * ricciNormSq (t : Real) x *
              (ricciNormSq (t : Real) x - scalar (t : Real) x ^ 2 / 3) -
            2 * Q (t : Real) x) / scalar (t : Real) x))
      D.carrier
      (t : Real) := by
  have hRic' := hRic t x
  have hSq' := hSq t x
  have hDeriv0 :
      HasDerivWithinAt
        (fun s : Real => ricciNormSq s x - scalar s x ^ 2 / 3)
        ((ricciNormLap (t : Real) x +
            (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x)) -
          ((1 : Real) / 3) *
            (scalarCurvatureSqLaplacian (t : Real) x +
              (-2 * gradScalarNormSq (t : Real) x +
                4 * scalar (t : Real) x * ricciNormSq (t : Real) x)))
        D.carrier
        (t : Real) := by
    have hsub := hRic'.sub (hSq'.const_mul ((1 : Real) / 3))
    have hfun :
        ((fun s : Real => ricciNormSq s x) -
          fun s : Real => ((1 : Real) / 3) * scalar s x ^ 2) =
          fun s : Real => ricciNormSq s x - scalar s x ^ 2 / 3 := by
      funext s
      simp only [Pi.sub_apply]
      ring
    rw [← hfun]
    exact hsub
  have hValue :
      ((ricciNormLap (t : Real) x +
          (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x)) -
        ((1 : Real) / 3) *
          (scalarCurvatureSqLaplacian (t : Real) x +
            (-2 * gradScalarNormSq (t : Real) x +
              4 * scalar (t : Real) x * ricciNormSq (t : Real) x))) =
      traceFreeRicciNormSqLaplacian (t : Real) x +
        (-2 * nablaRicNormSq (t : Real) x +
          ((2 : Real) / 3) * gradScalarNormSq (t : Real) x +
          (4 * ricciNormSq (t : Real) x *
              (ricciNormSq (t : Real) x - scalar (t : Real) x ^ 2 / 3) -
            2 * Q (t : Real) x) / scalar (t : Real) x) := by
    rw [hLap t x, ← hRel (t : Real) x hR]
    ring
  rw [hValue] at hDeriv0
  exact hDeriv0

end DifferentialGeometry.Analysis.Parabolic
