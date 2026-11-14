module

public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassLocalClassTransport
public import DifferentialGeometry.Topology.Manifold.Orientation.LocalClassTransport
public import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
import all DifferentialGeometry.Topology.ThreeManifold.StandardFactors

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

theorem exists_unique_fundamentalClass_sphereThree
    (o : TangentOrientationSection SphereThree) :
    ∃! z : IntegralHomology SphereThree 3, ∀ x : SphereThree,
      absoluteToRelative SphereThree ({x}ᶜ) 3 z = localOrientationClass o x :=
  ThreeManifold.exists_unique_fundamentalClass_sphereThree_of_localClassTransport o
    (localClassTransport_of_preconnectedSpace o)

end DifferentialGeometry.Topology.ThreeManifold
