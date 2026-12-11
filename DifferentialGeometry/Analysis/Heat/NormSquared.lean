module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.TimeInterval
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Norm

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Heat

open scoped BigOperators

open DifferentialGeometry.Geometry.TensorField.Coordinates

variable {Idx : Type*} [Fintype Idx]
variable {M : Type*}

theorem hasDerivWithinAt_of_laplacian_eq
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {u lap inner next reaction : Real -> M -> Real} {t : Real} (x : M)
    (hdt : HasDerivWithinAt (fun s : Real => u s x)
      (2 * inner t x + reaction t x) D.carrier t)
    (hlap : lap t x = 2 * inner t x + 2 * next t x) :
    HasDerivWithinAt (fun s : Real => u s x)
      (lap t x + (-2 * next t x + reaction t x)) D.carrier t := by
  refine hdt.congr_deriv ?_
  rw [hlap]
  ring

theorem hasDerivWithinAt_compNormSqMulti_of_components {r : Nat}
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {u du lu : Real -> M -> (Fin r -> Idx) -> Real}
    {normLap nextNormSq : Real -> M -> Real} {t : Real} (x : M)
    (hdt : forall m : Fin r -> Idx,
      HasDerivWithinAt (fun s : Real => u s x m) (du t x m) D.carrier t)
    (hlap : normLap t x =
      2 * (∑ m : Fin r → Idx, lu t x m * u t x m) + 2 * nextNormSq t x) :
    HasDerivWithinAt (fun s : Real => compNormSqMulti (u s x))
      (normLap t x +
        (-2 * nextNormSq t x +
          2 * (∑ m : Fin r → Idx, (du t x m - lu t x m) * u t x m)))
      D.carrier t := by
  classical
  have hsum :
      HasDerivWithinAt
        (fun s : Real => ∑ m : Fin r → Idx, (u s x m) ^ 2)
        (∑ m : Fin r → Idx, 2 * u t x m * du t x m)
        D.carrier t := by
    refine HasDerivWithinAt.fun_sum ?_
    intro m _hm
    have hm := hdt m
    have hmul := hm.mul hm
    have hgoal :
        HasDerivWithinAt (fun s : Real => u s x m * u s x m)
          (2 * u t x m * du t x m) D.carrier t := by
      refine hmul.congr_deriv ?_
      ring
    simpa [pow_two] using hgoal
  have hsum' :
      HasDerivWithinAt (fun s : Real => compNormSqMulti (u s x))
        (2 * (∑ m : Fin r → Idx, du t x m * u t x m))
        D.carrier t := by
    rw [show (∑ m : Fin r → Idx, 2 * u t x m * du t x m) =
        2 * (∑ m : Fin r → Idx, du t x m * u t x m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring] at hsum
    simpa [compNormSqMulti] using hsum
  have hval :
      normLap t x +
          (-2 * nextNormSq t x +
            2 * (∑ m : Fin r → Idx, (du t x m - lu t x m) * u t x m)) =
        2 * (∑ m : Fin r → Idx, du t x m * u t x m) := by
    rw [hlap]
    have hpair :
        (∑ m : Fin r → Idx, lu t x m * u t x m) +
            (∑ m : Fin r → Idx, (du t x m - lu t x m) * u t x m) =
          ∑ m : Fin r → Idx, du t x m * u t x m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [← hpair]
    ring
  rw [hval]
  exact hsum'

end DifferentialGeometry.Analysis.Heat
