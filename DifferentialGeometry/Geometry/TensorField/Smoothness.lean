module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.TensorField.Field

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold _root_.Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiff_inner0S {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A B : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s (A x) (B x)) := by
  have hfun : (fun x : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s (A x) (B x)) =
      fun x : M => (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s ((A + B) x) -
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (A x) - DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (B x)) * (1 / 2 : Real) := by
    funext x
    have hsplit : (A + B) x = A x + B x := rfl
    rw [hsplit, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_add]
    ring
  rw [hfun]
  exact (((DifferentialGeometry.Geometry.Connection.MetricTrace.normSq0S_smooth (I := I) g (A + B)).sub (DifferentialGeometry.Geometry.Connection.MetricTrace.normSq0S_smooth (I := I) g A)).sub
    (DifferentialGeometry.Geometry.Connection.MetricTrace.normSq0S_smooth (I := I) g B)).mul contMDiff_const

end DifferentialGeometry.Geometry.TensorField
