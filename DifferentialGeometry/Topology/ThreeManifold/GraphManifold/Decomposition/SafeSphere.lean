module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeNeighbourhoods
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem sphere_safeNeighbourhoods :
    Nonempty (SafeNeighbourhoods (spherePreparedW sphereJunctions).rows) :=
  exists_safeNeighbourhoods _

theorem sphere_edgeEnd_card :
    Nat.card (spherePreparedW sphereJunctions).rows.edge.EdgeEnd = 4 := by
  rw [← Nat.card_congr (spherePreparedW sphereJunctions).rows.edgeModels.endpointEquiv]
  change Nat.card (Fin 2 × Bool) = 4
  simp

theorem sphere_rimBase_injective :
    Injective fun e : (spherePreparedW sphereJunctions).rows.edge.EdgeEnd =>
      (spherePreparedW sphereJunctions).rows.junctions.rimBase e.1 :=
  Rows.rimBase_injective _

theorem sphere_sharedSet_disjoint_edgePiece :
    Disjoint ((spherePreparedW sphereJunctions).rows.sharedSet sphereSharedFace)
      (spherePreparedW sphereJunctions).rows.edge.edgePiece :=
  Rows.sharedSet_disjoint_edgePiece (spherePreparedW sphereJunctions).rows
    sphereSharedFace

theorem sphere_sharedSet_disjoint_region :
    Disjoint ((spherePreparedW sphereJunctions).rows.sharedSet sphereSharedFace)
      (spherePreparedW sphereJunctions).rows.circle.region :=
  Rows.sharedSet_disjoint_region (spherePreparedW sphereJunctions).rows
    sphereSharedFace

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
