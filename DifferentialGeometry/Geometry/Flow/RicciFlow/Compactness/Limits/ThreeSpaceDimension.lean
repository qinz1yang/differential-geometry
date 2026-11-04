module

public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (isScaledSurvivorData exists_isScaledSurvivorData_of_isTracedRegion)

open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (scaleMetric_restrictOpenOfSubset mem_Icc_of_mem_window riemannianBallOf_scaleMetric_eq)

instance instNeZeroFinrankThreeSpace : NeZero (Module.finrank ℝ ThreeSpace) :=
  ⟨by simp⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

end FILL910
