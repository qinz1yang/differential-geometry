module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.Tensor.Pullback
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℝ F

theorem curvCovDeriv_pullbackMetric
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (k : ℕ) (x : M)
    (v : Fin (k + 4) → TangentSpace I x) :
    curvCovDeriv (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) k x v =
      curvCovDeriv (I := J) (M := N) g k (Phi x)
        (fun i => mfderiv I J (Phi : M → N) x (v i)) := by
  revert x
  induction k with
  | zero =>
      intro x v
      exact DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricRm04_cross (I := I) (J := J) g Phi x v
  | succ k ih =>
      intro x v
      rw [curvCovDeriv_succ (I := I) (M := M)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) k,
        curvCovDeriv_succ (I := J) (M := N) g k,
        curvStep_eq_covStep (I := I) (M := M)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) k,
        curvStep_eq_covStep (I := J) (M := N) g k]
      exact DifferentialGeometry.Geometry.Metric.Tensor.cov_step_pullback_metric g Phi
        (curvCovDeriv (I := I) (M := M)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) k)
        (curvCovDeriv (I := J) (M := N) g k) ih x v

end DifferentialGeometry.Geometry.Curvature
