module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramContinuity

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.SolutionFamily

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem continuousOn_chartGram (S : SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M => chartGramMatrix (S.metric q.1) α q.2 i j)
      (D.carrier ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
  hS.smoothMetric.metricTensor_cont.continuousOn_chartGram α i j

end DifferentialGeometry.RicciFlow.SolutionFamily
