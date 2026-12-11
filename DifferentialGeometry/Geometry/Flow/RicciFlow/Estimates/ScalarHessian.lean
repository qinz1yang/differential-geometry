module

public import DifferentialGeometry.Geometry.Metric.Family.RicciTowerTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.NormBounds
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem normSq_scalarHess_le_second_curvature
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) :
    normSq0S (S.metric t) x 2
      (hessianSec (I := I) (S.connection t)
        (metricCov_smooth (S.metric t))
        (S.scalar t) (scalarSmoothOfSolution S t) x) ≤
      (Module.finrank ℝ E : ℝ) ^ 10 * nablaKRm04NormSqIntrinsic S 2 t x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let g := S.metric t
  let Ric := metricRicci (I := I) g
  have hHess := normSq_hessian_metricTrace_le g Ric x
  have hRic := DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le S t 2 x
  change normSq0S g x 4 (iterCov g 2 Ric 2 x) ≤
    (Module.finrank ℝ E : ℝ) ^ 6 * nablaKRm04NormSqIntrinsic S 2 t x at hRic
  change normSq0S g x 2
      (hessianSec (I := I) (S.connection t)
        (metricCov_smooth g) (S.scalar t) (scalarSmoothOfSolution S t) x) ≤
    (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (iterCov g 2 Ric 2 x) at hHess
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (iterCov g 2 Ric 2 x) := hHess
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 *
        ((Module.finrank ℝ E : ℝ) ^ 6 * nablaKRm04NormSqIntrinsic S 2 t x) :=
      mul_le_mul_of_nonneg_left hRic (by positivity)
    _ = _ := by ring

theorem sqrt_normSq_scalarHess_le_second_curvature
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) :
    Real.sqrt (normSq0S (S.metric t) x 2
      (hessianSec (I := I) (S.connection t)
        (metricCov_smooth (S.metric t))
        (S.scalar t) (scalarSmoothOfSolution S t) x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 5 *
        Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) := by
  let g := S.metric t
  let Ric := metricRicci (I := I) g
  have hHess := sqrt_normSq_hessian_metricTrace_le (I := I) g Ric x
  have hRic := DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le (I := I) S t 2 x
  change normSq0S (I := I) g x 4 (iterCov (I := I) g 2 Ric 2 x) ≤
    (Module.finrank ℝ E : ℝ) ^ 6 *
      nablaKRm04NormSqIntrinsic (I := I) S 2 t x at hRic
  change Real.sqrt (normSq0S (I := I) g x 2
      (hessianSec (I := I) (S.connection t)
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
