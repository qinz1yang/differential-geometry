module

public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn

public section


noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartInvGramMatrix_family_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {K : Set Real} (hK : K ⊆ D.regular) (alpha : M)
    (i j : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        chartInvGramMatrix (I := I) (G.metric q.1.1) alpha q.2 i j)
      {q : {t : Real // t ∈ K} × M |
        q.2 ∈ chartLeviCivitaGoodSet (I := I) alpha} := by
  have hincl : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        ((q.1 : Real), extChartAt I alpha q.2))
      {q : {t : Real // t ∈ K} × M |
        q.2 ∈ chartLeviCivitaGoodSet (I := I) alpha} :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) alpha).comp
        continuous_snd.continuousOn (fun q hq =>
          chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq))
  have hraw := DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartInvGramOnE_continuousOn
    (I := I) hG hK alpha i j
  refine (hraw.comp hincl (fun q hq =>
    ⟨q.1.2, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq⟩)).congr ?_
  intro q hq
  change (chartInvGramMatrix (I := I) (G.metric q.1.1) alpha q.2) i j =
    chartInvGramOnE (I := I) (G.metric q.1.1) alpha i j
      (extChartAt I alpha q.2)
  rw [chartInvGramOnE_def,
    (extChartAt I alpha).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq)]
end Operator
end Geometry
end DifferentialGeometry
