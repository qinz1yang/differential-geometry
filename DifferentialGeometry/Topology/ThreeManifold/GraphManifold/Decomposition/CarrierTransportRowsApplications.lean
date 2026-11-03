module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportJunctionsApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersLabelled

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def sphereRowsTransported :
    Rows sphereW ((BoundaryTori.empty sphereW).transport74 sphereRefl) :=
  (sphereRowsOf sphereJunctions).transport74 sphereRefl rfl

theorem sphereRowsTransported_card :
    Nat.card sphereRowsTransported.edge.EdgeEnd = 4 :=
  sphereJunctionsTransported_card

theorem sphereRowsTransported_region :
    sphereRowsTransported.circle.region =
      sphereRefl '' (sphereRowsOf sphereJunctions).circle.region :=
  ((sphereRowsOf sphereJunctions).transport74_sets sphereRefl rfl).2.2.2.1

def configurationRowsTransported (b : Bool) :
    Rows (Configuration.configurationW b)
      ((BoundaryTori.empty (Configuration.configurationW b)).transport74
        (Diffeomorph.refl (Configuration.configurationW b).model (Configuration.configurationW b).Carrier ∞)) :=
  (Configuration.configurationRows b).transport74
    (Diffeomorph.refl (Configuration.configurationW b).model (Configuration.configurationW b).Carrier ∞) rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
