module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.NormBounds
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem normSq_scalarHess_le_second_curvature
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    normSq0S (S.base.metric t) x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth (S.base.metric t))
        (S.scalar t) (scalarSmoothOfSolution S t) x) ≤
      (Module.finrank ℝ E : ℝ) ^ 10 * nablaKRm04NormSqIntrinsic S 2 t x := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let g := S.base.metric t
  let Ric := metricRicci (I := I) g
  have hHess := normSq_hessian_metricTrace_le g Ric x
  have hRic := ricTower_normSq_le S t 2 x
  change normSq0S g x 4 (iterCov g 2 Ric 2 x) ≤
    (Module.finrank ℝ E : ℝ) ^ 6 * nablaKRm04NormSqIntrinsic S 2 t x at hRic
  change normSq0S g x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth g) (S.scalar t) (scalarSmoothOfSolution S t) x) ≤
    (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (iterCov g 2 Ric 2 x) at hHess
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (iterCov g 2 Ric 2 x) := hHess
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 *
        ((Module.finrank ℝ E : ℝ) ^ 6 * nablaKRm04NormSqIntrinsic S 2 t x) :=
      mul_le_mul_of_nonneg_left hRic (by positivity)
    _ = _ := by ring

theorem sqrt_normSq_scalarHess_le_second_curvature
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    Real.sqrt (normSq0S (S.base.metric t) x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth (S.base.metric t))
        (S.scalar t) (scalarSmoothOfSolution S t) x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 5 *
        Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) := by
  let g := S.base.metric t
  let Ric := metricRicci (I := I) g
  have hHess := sqrt_normSq_hessian_metricTrace_le (I := I) g Ric x
  have hRic := ricTower_normSq_le (I := I) S t 2 x
  change normSq0S (I := I) g x 4 (iterCov (I := I) g 2 Ric 2 x) ≤
    (Module.finrank ℝ E : ℝ) ^ 6 *
      nablaKRm04NormSqIntrinsic (I := I) S 2 t x at hRic
  change Real.sqrt (normSq0S (I := I) g x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth (I := I) g) (S.scalar t)
        (scalarSmoothOfSolution (I := I) S t) x)) ≤
    (Module.finrank ℝ E : ℝ) ^ 2 *
      Real.sqrt (normSq0S (I := I) g x 4
        (iterCov (I := I) g 2 Ric 2 x)) at hHess
  have hsqrtRic :
      Real.sqrt (normSq0S (I := I) g x 4 (iterCov (I := I) g 2 Ric 2 x)) ≤
        (Module.finrank ℝ E : ℝ) ^ 3 *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 2 t x) := by
    have h := Real.sqrt_le_sqrt hRic
    have hp : (Module.finrank ℝ E : ℝ) ^ 6 =
        ((Module.finrank ℝ E : ℝ) ^ 3) ^ 2 := by ring
    rwa [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4
          (iterCov (I := I) g 2 Ric 2 x)) := hHess
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
        ((Module.finrank ℝ E : ℝ) ^ 3 *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 2 t x)) :=
      mul_le_mul_of_nonneg_left hsqrtRic (sq_nonneg _)
    _ = (Module.finrank ℝ E : ℝ) ^ 5 *
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 2 t x) := by ring

end DifferentialGeometry.RicciFlow
