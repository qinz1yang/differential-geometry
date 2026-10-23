import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeNeighbourhoods
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem sphere_safeNeighbourhoods_GSAFE :
    Nonempty (ProducerSafeNeighbourhoods (spherePreparedW sphereJunctions).rows) :=
  exists_safeNeighbourhoods_GSAFE _

theorem sphere_edgeEnd_card_GSAFE :
    Nat.card (spherePreparedW sphereJunctions).rows.edge.EdgeEnd = 4 := by
  rw [← Nat.card_congr (spherePreparedW sphereJunctions).rows.edgeModels.endpointEquiv]
  change Nat.card (Fin 2 × Bool) = 4
  simp

theorem sphere_rimBase_injective_GSAFE :
    Injective fun e : (spherePreparedW sphereJunctions).rows.edge.EdgeEnd =>
      (spherePreparedW sphereJunctions).rows.junctions.rimBase e.1 :=
  FC39RowsV2.rimBase_injective_GSAFE _

theorem sphere_sharedSet_disjoint_edgePiece_GSAFE :
    Disjoint ((spherePreparedW sphereJunctions).rows.sharedSet sphereSharedFace)
      (spherePreparedW sphereJunctions).rows.edge.edgePiece :=
  FC39RowsV2.sharedSet_disjoint_edgePiece_GSAFE (spherePreparedW sphereJunctions).rows
    sphereSharedFace

theorem sphere_sharedSet_disjoint_region_GSAFE :
    Disjoint ((spherePreparedW sphereJunctions).rows.sharedSet sphereSharedFace)
      (spherePreparedW sphereJunctions).rows.circle.region :=
  FC39RowsV2.sharedSet_disjoint_region_GSAFE (spherePreparedW sphereJunctions).rows
    sphereSharedFace

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
