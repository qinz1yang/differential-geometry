module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff

universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Abstract

variable {V : Type*} [TopologicalSpace V] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace V]
  [IsManifold ThreeModel ∞ V] [T2Space V] [SigmaCompactSpace V]

abbrev flowOn (L : ℝ → SmoothRiemannianMetric ThreeModel V) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := V) :=
  { metric := L }

end Abstract

end DifferentialGeometry.RicciFlow.LongTime
