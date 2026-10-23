import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportJunctionsConsumer74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersLabelled

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

def sphereRowsTransported74 :
    FC39RowsV2 sphereW ((BoundaryTori.empty sphereW).transport74 sphereRefl74) :=
  (sphereRowsOf sphereJunctions).transport74 sphereRefl74 rfl

theorem sphereRowsTransported74_card :
    Nat.card sphereRowsTransported74.edge.EdgeEnd = 4 :=
  sphereJunctionsTransported74_card

theorem sphereRowsTransported74_region :
    sphereRowsTransported74.circle.region =
      sphereRefl74 '' (sphereRowsOf sphereJunctions).circle.region :=
  ((sphereRowsOf sphereJunctions).transport74_sets sphereRefl74 rfl).2.2.2.1

def configurationRowsTransported74 (b : Bool) :
    FC39RowsV2 (X136.configurationW b)
      ((BoundaryTori.empty (X136.configurationW b)).transport74
        (Diffeomorph.refl (X136.configurationW b).model (X136.configurationW b).Carrier ∞)) :=
  (X136.configurationRows b).transport74
    (Diffeomorph.refl (X136.configurationW b).model (X136.configurationW b).Carrier ∞) rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
