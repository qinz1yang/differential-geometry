import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Family.Basic

noncomputable section

open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.ReducedLength

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]

structure MetricPotentialFamily (D : RealTimeInterval) where
  metric : Real → SmoothRiemannianMetric I M
  scalar : Real → M → Real
  smoothMetric : MetricFamilySmoothOn (I := I) (M := M) D metric
  scalarCont : ContinuousOn (fun q : Real × M => scalar q.1 q.2)
    (D.carrier ×ˢ (Set.univ : Set M))
  ricciCont : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 D.carrier
    (fun t x => metricRicciAt (I := I) (M := M) (metric t) x)
  rm04Cont : tensor0SFamilyContinuousOnSet (I := I) (M := M) 4 D.carrier
    (fun t x => metricRm04At (I := I) (M := M) (metric t) x)

end DifferentialGeometry.Geometry.Comparison.ReducedLength
