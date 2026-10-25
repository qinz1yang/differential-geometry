import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChartPointPushing
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FundamentalClassExistenceReduction
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.Homology.IntegralChainMaps
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Topology.ThreeManifold.LocalOrientation
import DifferentialGeometry.Topology.Manifold.Orientation.LocalClassTransport

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

theorem exists_unique_fundamentalClass_sphereThree
    (o : TangentOrientationSection SphereThree) :
    ∃! z : IntegralHomology SphereThree 3, ∀ x : SphereThree,
      absoluteToRelative SphereThree ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_sphereThree_of_localClassTransport o
    (localClassTransport_of_preconnectedSpace o)

end DifferentialGeometry.RicciFlow.Surgery.Topology
