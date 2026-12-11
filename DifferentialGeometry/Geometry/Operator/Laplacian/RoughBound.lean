module

public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.TraceBound

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]

theorem normSq0S_roughLap0SField_le (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) :
    normSq0S (I := I) g x s (roughLap0SField (I := I) g T x) ≤
      (Module.finrank Real E : Real) ^ (s + 2) *
        normSq0S (I := I) g x (s + 2)
          (metricNabla0S (I := I) g (metricNabla0S (I := I) g T) x) := by
  simpa only [roughLap0SField_apply, roughLap0STensor] using
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.traceNormSq_le (I := I) (s := s) g x
      (metricNabla0S (I := I) g (metricNabla0S (I := I) g T) x))

end DifferentialGeometry.Geometry.Operator
