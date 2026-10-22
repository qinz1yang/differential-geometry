import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WorldBridges

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

abbrev ClosedOrientedManifold.ofSmoothOrientation (M : Type u) [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    (o : DifferentialGeometry.Topology.Manifold.SmoothOrientation ThreeModel M) :
    ClosedOrientedManifold.{u} 3 :=
  (OrientedThreeStage.ofSmoothOrientation M o).toClosedOrientedManifold

abbrev ClosedOrientedManifold.smoothOrientation (P : ClosedOrientedManifold.{u} 3) :
    DifferentialGeometry.Topology.Manifold.SmoothOrientation ThreeModel P.Carrier :=
  (OrientedThreeStage.ofClosedOrientedManifold P).smoothOrientation

theorem ClosedOrientedManifold.ofSmoothOrientation_smoothOrientation
    (P : ClosedOrientedManifold.{u} 3) :
    ClosedOrientedManifold.ofSmoothOrientation P.Carrier P.smoothOrientation = P := by
  have h := congrArg OrientedThreeStage.toClosedOrientedManifold
    (OrientedThreeStage.ofSmoothOrientation_smoothOrientation
      (OrientedThreeStage.ofClosedOrientedManifold P))
  rwa [OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold] at h

end DifferentialGeometry.Topology
