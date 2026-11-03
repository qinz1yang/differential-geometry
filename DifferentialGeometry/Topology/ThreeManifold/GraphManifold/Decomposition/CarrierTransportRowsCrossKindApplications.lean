module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportJunctionsApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportRowsCrossKind
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersLabelled

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem Rows.transportCrossKind_eq_transport {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (hk : W₀.kind = W₁.kind)
    {E : BoundaryTori W₀ n} (Rw : Rows W₀ E) :
    Rw.transportCrossKind e = Rw.transport74 e hk :=
  rfl

def sphereRowsTransportedCrossKind :
    Rows sphereW ((BoundaryTori.empty sphereW).transport74 sphereRefl) :=
  (sphereRowsOf sphereJunctions).transportCrossKind sphereRefl

theorem sphereRowsTransportedCrossKind_card :
    Nat.card sphereRowsTransportedCrossKind.edge.EdgeEnd = 4 :=
  sphereJunctionsTransported_card

theorem sphereRowsTransportedCrossKind_region :
    sphereRowsTransportedCrossKind.circle.region =
        sphereRefl '' (sphereRowsOf sphereJunctions).circle.region ∧
      edgeExcisedRegion sphereRowsTransportedCrossKind.slim sphereRowsTransportedCrossKind.edge =
        sphereRefl '' edgeExcisedRegion (sphereRowsOf sphereJunctions).slim
          (sphereRowsOf sphereJunctions).edge :=
  ⟨((sphereRowsOf sphereJunctions).transportCrossKind_sets sphereRefl).2.2.2.1,
    ((sphereRowsOf sphereJunctions).transportCrossKind_sets sphereRefl).2.2.2.2.2.2.1⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
