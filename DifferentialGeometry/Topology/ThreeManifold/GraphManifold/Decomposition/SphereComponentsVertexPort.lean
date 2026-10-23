import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ComponentEquiv
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.VertexPortLayers
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointWide

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem sphereTotalComponentEquiv_G1 :
    ∃ e : (Fin sphereEdgeModels.intervalCount ⊕ Fin sphereEdgeModels.circleCount) ≃
        sphereEdgeBundle.EdgeActualComponent,
      ∀ s, (e s).1 = sphereEdgeBundle.wholeComponent (sphereEdgeModels.componentEquiv s) :=
  totalComponentEquiv_G1 sphereEdgeBundle sphereEdgeModels

theorem sphereRowsTotalComponentEquiv_G1 :
    ∃ e : (Fin (spherePreparedW sphereJunctions).rows.edgeModels.intervalCount ⊕
          Fin (spherePreparedW sphereJunctions).rows.edgeModels.circleCount) ≃
        (spherePreparedW sphereJunctions).rows.edge.EdgeActualComponent,
      ∀ s, (e s).1 = (spherePreparedW sphereJunctions).rows.edge.wholeComponent
        ((spherePreparedW sphereJunctions).rows.edgeModels.componentEquiv s) :=
  totalComponentEquiv_G1 _ _

theorem sphere_edgeActualComponent_card_G1 :
    Nat.card sphereEdgeBundle.EdgeActualComponent = 2 := by
  rw [← Nat.card_congr sphereEdgeModels.totalComponentEquivOf_G1]
  change Nat.card (Fin 2 ⊕ Fin 0) = 2
  simp

theorem sphere_actualComponent_handle_G1 (i : Fin 2) :
    (sphereEdgeModels.totalComponentEquivOf_G1 (.inl i)).1 =
      range (sphereEdgeModels.intervalTriv i).map :=
  (sphereEdgeModels.intervalTriv_range i).symm

theorem sphereExistsVertexLayer_G1 :
    ∃ V : VertexLayer sphereW,
      Nonempty (VertexModelLink (spherePreparedW sphereJunctions).rows V) :=
  exists_vertexLayer_G1 _

theorem sphere_vertexCount_G1 {V : VertexLayer sphereW}
    (vlink : VertexModelLink (spherePreparedW sphereJunctions).rows V) : V.vertexCount = 3 :=
  vlink.vertexCount_eq_G1

theorem sphere_vertexLayer_G1_vertex_zero :
    (vertexLayer_G1 (spherePreparedW sphereJunctions).rows).vertex (0 : Fin 3) =
      sphereVertexLayer.vertex (0 : Fin 3) :=
  rfl

theorem sphereExistsPortLayer_G1 :
    ∃ O : PortLayer sphereW (BoundaryTori.empty sphereW) sphereVertexLayer,
      PortModelLink (spherePreparedW sphereJunctions).rows sphereVertexModelLinkW O :=
  exists_portLayer_G1 _ _ _

theorem sphere_portLayer_G1_eq :
    portLayer_G1 (spherePreparedW sphereJunctions).rows sphereVertexLayer sphereVertexModelLinkW =
      spherePortLayer := by
  unfold portLayer_G1 spherePortLayer
  congr 1

theorem sphereVertexLayerPortLayer_G1 :
    ∃ V : VertexLayer sphereW,
      ∃ vlink : VertexModelLink (spherePreparedW sphereJunctions).rows V,
        ∃ O : PortLayer sphereW (BoundaryTori.empty sphereW) V,
          PortModelLink (spherePreparedW sphereJunctions).rows vlink O :=
  exists_vertexLayer_portLayer_G1 _

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
