import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportJunctionsConsumer74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportRowsCross74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersLabelled

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem FC39RowsV2.transportCross74_eq_transport74 {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (hk : W₀.kind = W₁.kind)
    {E : BoundaryTori W₀ n} (Rw : FC39RowsV2 W₀ E) :
    Rw.transportCross74 e = Rw.transport74 e hk :=
  rfl

def sphereRowsTransportedCross74 :
    FC39RowsV2 sphereW ((BoundaryTori.empty sphereW).transport74 sphereRefl74) :=
  (sphereRowsOf sphereJunctions).transportCross74 sphereRefl74

theorem sphereRowsTransportedCross74_card :
    Nat.card sphereRowsTransportedCross74.edge.EdgeEnd = 4 :=
  sphereJunctionsTransported74_card

theorem sphereRowsTransportedCross74_region :
    sphereRowsTransportedCross74.circle.region =
        sphereRefl74 '' (sphereRowsOf sphereJunctions).circle.region ∧
      regionM3 sphereRowsTransportedCross74.slim sphereRowsTransportedCross74.edge =
        sphereRefl74 '' regionM3 (sphereRowsOf sphereJunctions).slim
          (sphereRowsOf sphereJunctions).edge :=
  ⟨((sphereRowsOf sphereJunctions).transportCross74_sets sphereRefl74).2.2.2.1,
    ((sphereRowsOf sphereJunctions).transportCross74_sets sphereRefl74).2.2.2.2.2.2.1⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
