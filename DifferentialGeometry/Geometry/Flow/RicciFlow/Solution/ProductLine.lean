module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Product
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Product

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

theorem isSolutionOn_const_scaleMetric_euclideanMetric (c : ℝ) (hc : 0 < c)
    (D : Analysis.TimeInterval.RealTimeInterval) :
    IsSolutionOn (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
      (DifferentialGeometry.euclideanMetric (E := ℝ)))) D := by
  refine isSolutionOn_const_of_ricciTensor_eq_zero (DifferentialGeometry.scaleMetric
    (I := 𝓘(ℝ, ℝ)) c hc (DifferentialGeometry.euclideanMetric (E := ℝ))) ?_ D
  intro y v w
  rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor
    (g := DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
      (DifferentialGeometry.euclideanMetric (E := ℝ))) y v w]
  exact metricRicciAt_scaleMetric_euclideanMetric c hc y
    (vec2 (I := 𝓘(ℝ, ℝ)) (x := y) v w)

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem isSolutionOn_prod_scaleMetric_euclideanMetric [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (c : ℝ) (hc : 0 < c) :
    IsSolutionOn (S.prod (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (DifferentialGeometry.scaleMetric
      (I := 𝓘(ℝ, ℝ)) c hc (DifferentialGeometry.euclideanMetric (E := ℝ))))) D :=
  isSolutionOn_prod S hS _ (isSolutionOn_const_scaleMetric_euclideanMetric c hc D)

end Product

end DifferentialGeometry.RicciFlow
