import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportJunctionsConsumer74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersLabelled

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def sphereRowsTransported74 :
    Rows sphereW ((BoundaryTori.empty sphereW).transport74 sphereRefl74) :=
  (sphereRowsOf sphereJunctions).transport74 sphereRefl74 rfl

theorem sphereRowsTransported74_card :
    Nat.card sphereRowsTransported74.edge.EdgeEnd = 4 :=
  sphereJunctionsTransported74_card

theorem sphereRowsTransported74_region :
    sphereRowsTransported74.circle.region =
      sphereRefl74 '' (sphereRowsOf sphereJunctions).circle.region :=
  ((sphereRowsOf sphereJunctions).transport74_sets sphereRefl74 rfl).2.2.2.1

def configurationRowsTransported74 (b : Bool) :
    Rows (Configuration.configurationW b)
      ((BoundaryTori.empty (Configuration.configurationW b)).transport74
        (Diffeomorph.refl (Configuration.configurationW b).model (Configuration.configurationW b).Carrier ∞)) :=
  (Configuration.configurationRows b).transport74
    (Diffeomorph.refl (Configuration.configurationW b).model (Configuration.configurationW b).Carrier ∞) rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
