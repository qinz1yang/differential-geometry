module

public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantCurvature
public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : ℝ) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) S k t x =
      CurvatureOperator.Derivatives.curvDerivNormSq k (S.metric t) x := by
  rw [nablaKRm04NormSqIntrinsic, CurvatureOperator.Derivatives.curvDerivNormSq]
  exact normSq0S_apply_eq_of_heq (S.metric t) x (Nat.add_comm 4 k)
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_heq_curvCovDeriv S t k)

omit [SigmaCompactSpace M] in
theorem nablaKRm04NormSqIntrinsic_eq_curvDerivNorm_sq (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : ℝ) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) S k t x =
      CurvatureOperator.Derivatives.curvDerivNorm k (S.metric t) x ^ 2 := by
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, CurvatureOperator.Derivatives.curvDerivNorm]
  exact (Real.sq_sqrt (normSq0S_nonneg _ x _ _)).symm

omit [SigmaCompactSpace M] in
theorem sqrt_nablaKRm04NormSqIntrinsic_eq_curvDerivNorm (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : ℝ) (x : M) :
    Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S k t x) =
      CurvatureOperator.Derivatives.curvDerivNorm k (S.metric t) x := by
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq]
  rfl

end DifferentialGeometry.RicciFlow
