module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.CurvatureDerivativeNormIdentity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarHessian
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

noncomputable section
namespace DifferentialGeometry.RicciFlow
open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

theorem sqrt_scalarHess_le_of_curvDerivNorm
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (B : ℝ)
    (hjet : curvDerivNorm (I := I) (M := M) 2 (S.base.metric t) x ≤ B) :
    Real.sqrt (normSq0S (I := I) (S.base.metric t) x 2
      (hessianSec (I := I) (S.base.connection t)
        (metricCov_smooth (I := I) (S.base.metric t))
        (S.scalar t) (scalarSmoothOfSolution S t) x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 5 * B := by
  have hbase := sqrt_normSq_scalarHess_le_second_curvature (I := I) S t x
  have hjet' : Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) ≤ B := by
    have heq := curvNormSq_eq (I := I) S 2 t x
    change Real.sqrt (curvDerivNormSq (I := I) (M := M) 2 (S.base.metric t) x) ≤ B at hjet
    rw [heq] at hjet
    exact hjet
  exact hbase.trans (mul_le_mul_of_nonneg_left hjet' (by positivity))

end DifferentialGeometry.RicciFlow
