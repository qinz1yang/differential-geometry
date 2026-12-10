module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ChartGramContinuity
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramContinuity
public import DifferentialGeometry.Analysis.Matrix.Continuity

public section

noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}


theorem continuousOn_volume (S : SolutionFamily (I := I) (M := M)) (hS : RicciFlow.IsSolutionOn S D) :
    ContinuousOn (fun t => (riemannianVolumeMeasure I M (S.metric t) univ).toReal)
      D.carrier := by
  have hi := Analysis.Integration.Measure.Family.continuousOn_integral_riemannianVolumeMeasure_of_compact_support
    S.metric
    hS.smoothMetric.metricTensor_cont.continuousOn_chartGram
    (fun _ _ => (1 : ℝ)) continuousOn_const isCompact_univ
    (fun _ _ _ hx => (hx (mem_univ _)).elim)
  simpa only [integral_const, smul_eq_mul, mul_one, Measure.real_def] using hi


end DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
