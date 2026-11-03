module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
public import DifferentialGeometry.Geometry.Metric.RiemannianMetricTensor

@[expose] public section

noncomputable section

namespace DifferentialGeometry.TensorMetric

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

section Trace

variable {s : ℕ}

omit [SigmaCompactSpace M] [T2Space M] in
theorem traceNormSq_le (g : SmoothRiemannianMetric I M) (x : M)
    (V : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x) :
    normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g V) ≤
      (Module.finrank Real E : Real) ^ (s + 2) * normSq0S (I := I) g x (s + 2) V := by
  simpa using (Tensor0SBundle.trace_normSq_rank_le (I := I) (x := x) g V)

end Trace

end DifferentialGeometry.TensorMetric
