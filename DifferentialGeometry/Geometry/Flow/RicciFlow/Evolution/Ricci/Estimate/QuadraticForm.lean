import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciQuadraticForm

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricci_quadratic_form_bound_of_solution_curvature_bound
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {t C : Real} (x : M) (v : TangentSpace I x)
    (hcurv :
      normSq0S (I := I) (S.base.metric t) x 4
        (S.base.rm04 t x) ≤ C) :
    |ricciTensor (I := I) (S.base.metric t) x v v| ≤
      (Module.finrank Real E : Real) ^ 2 * Real.sqrt C *
        (S.base.metric t).inner x v v := by
  rw [← metricRicciAt_apply_eq_ricciTensor]
  have hric := abs_ricciTensor_le_finrank_sq_mul_sqrt_normSq
    (I := I) (M := M) (g := S.base.metric t) (x := x) v v
  have hvv : 0 ≤ (S.base.metric t).inner x v v :=
    DifferentialGeometry.metric_inner_self_nonneg (S.base.metric t) x v
  have hsqrt : Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
      (metricRm04At (I := I) (S.base.metric t) x)) ≤ Real.sqrt C := by
    apply Real.sqrt_le_sqrt
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hcurv
  calc
    |metricRicciAt (I := I) (M := M) (S.base.metric t) x
        (vec2 (I := I) v v)| ≤
        (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
            (metricRm04At (I := I) (S.base.metric t) x)) *
            Real.sqrt ((S.base.metric t).inner x v v) *
              Real.sqrt ((S.base.metric t).inner x v v) := hric
    _ = (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
            (metricRm04At (I := I) (S.base.metric t) x)) *
            (Real.sqrt ((S.base.metric t).inner x v v) *
              Real.sqrt ((S.base.metric t).inner x v v)) := by ring
    _ = (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
            (metricRm04At (I := I) (S.base.metric t) x)) *
            (S.base.metric t).inner x v v := by
      rw [Real.mul_self_sqrt hvv]
    _ ≤ (Module.finrank Real E : Real) ^ 2 * Real.sqrt C *
          (S.base.metric t).inner x v v := by
      apply mul_le_mul_of_nonneg_right _ hvv
      exact mul_le_mul_of_nonneg_left hsqrt (sq_nonneg _)

end DifferentialGeometry.RicciFlow
