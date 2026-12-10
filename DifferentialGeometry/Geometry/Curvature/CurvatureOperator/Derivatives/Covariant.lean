module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem curvStep_eq_covStep
    (g : SmoothRiemannianMetric I M) (a : Nat)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 4)) :
    curvCovDerivStep (I := I) g a A =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStep (I := I) g (a + 4) A := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStep_apply]
  rfl

end DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
