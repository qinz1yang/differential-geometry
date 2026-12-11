module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteFundamentalGroup
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

def RawPresentationFactorInheritance : Prop :=
  ∀ (M A B : ConnectedClosedOrientedManifold.{u} 3),
    Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum A B).toClosedOrientedManifold M.toClosedOrientedManifold) →
    Nontrivial (FundamentalGroup A.Carrier (chosenPoint A)) →
    Nontrivial (FundamentalGroup B.Carrier (chosenPoint B)) →
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier A)) ∧
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier B))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
