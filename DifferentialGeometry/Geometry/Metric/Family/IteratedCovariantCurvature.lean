module

public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNorm
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Defs

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_succ_eq_covStep (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ)
    (k : ℕ) :
    nablaKRm04Field (I := I) S t (k + 1) =
      Convergence.CovariantDerivative.covStep (S.metric t) (4 + k)
        (nablaKRm04Field (I := I) S t k) := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [Convergence.CovariantDerivative.covStep_apply]
  rfl

omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_eq_iteratedCurvatureTensor (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (k : ℕ) :
    nablaKRm04Field (I := I) S t k = iteratedCurvatureTensor (S.metric t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nablaKRm04Field_succ_eq_covStep, ih, iteratedCurvatureTensor_succ_eq_covStep]

omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_heq_curvCovDeriv (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ)
    (k : ℕ) :
    HEq (nablaKRm04Field (I := I) S t k)
      (CurvatureOperator.Derivatives.curvCovDeriv (S.metric t) k) := by
  rw [nablaKRm04Field_eq_iteratedCurvatureTensor]
  exact (curvCovDeriv_heq_iteratedCurvatureTensor (S.metric t) k).symm

end DifferentialGeometry.Geometry.Metric.Family
