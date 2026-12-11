module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def g0FlatCLM (g₀ : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] Tensor0SSpace 1 I x := by
  let _ : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  exact LinearMap.toContinuousLinearMap
    ((TensorInner.Cotangent.InverseMetric.dualToCotangentLinear (I := I) (x := x)).comp (TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g₀ x))

def metricComparisonDifferenceEndomorphism (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (inverseMetricSharpFib (I := I) g₁ x).comp (g0FlatCLM (I := I) g₀ x)
    - ContinuousLinearMap.id ℝ (TangentSpace I x)

end DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism

end
