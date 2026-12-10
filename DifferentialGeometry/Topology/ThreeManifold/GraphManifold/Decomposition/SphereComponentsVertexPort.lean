module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ComponentEquiv
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.VertexPortLayers
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointWide
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Existence

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem sphereTotalComponentEquiv :
    ∃ e : (Fin sphereEdgeModels.intervalCount ⊕ Fin sphereEdgeModels.circleCount) ≃
        sphereEdgeBundle.EdgeComponent,
      ∀ s, (e s).1 = sphereEdgeBundle.wholeComponent (sphereEdgeModels.componentEquiv s) :=
  totalComponentEquiv sphereEdgeBundle sphereEdgeModels

theorem sphereRowsTotalComponentEquiv :
    ∃ e : (Fin (spherePreparedW sphereJunctions).rows.edgeModels.intervalCount ⊕
          Fin (spherePreparedW sphereJunctions).rows.edgeModels.circleCount) ≃
        (spherePreparedW sphereJunctions).rows.edge.EdgeComponent,
      ∀ s, (e s).1 = (spherePreparedW sphereJunctions).rows.edge.wholeComponent
        ((spherePreparedW sphereJunctions).rows.edgeModels.componentEquiv s) :=
  totalComponentEquiv _ _

theorem sphere_edgeComponent_card :
    Nat.card sphereEdgeBundle.EdgeComponent = 2 := by
  rw [← Nat.card_congr sphereEdgeModels.totalComponentEquivOf]
  change Nat.card (Fin 2 ⊕ Fin 0) = 2
  simp

theorem sphere_actualComponent_handle (i : Fin 2) :
    (sphereEdgeModels.totalComponentEquivOf (.inl i)).1 =
      range (sphereEdgeModels.intervalTriv i).map :=
  (sphereEdgeModels.intervalTriv_range i).symm

theorem sphereExistsVertexLayer :
    ∃ V : VertexLayer sphereW,
      Nonempty (VertexModelLink (spherePreparedW sphereJunctions).rows V) :=
  exists_vertexLayer _

theorem sphere_vertexCount {V : VertexLayer sphereW}
    (vlink : VertexModelLink (spherePreparedW sphereJunctions).rows V) : V.vertexCount = 3 :=
  vlink.vertexCount_eq

theorem sphere_vertexLayer_vertex_zero :
    (vertexLayer (spherePreparedW sphereJunctions).rows).vertex (0 : Fin 3) =
      sphereVertexLayer.vertex (0 : Fin 3) :=
  rfl

theorem sphereExistsPortLayer :
    ∃ O : PortLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) sphereVertexLayer,
      PortModelLink (spherePreparedW sphereJunctions).rows sphereVertexModelLinkW O :=
  exists_portLayer _ _ _

theorem sphere_portLayer_eq :
    portLayer (spherePreparedW sphereJunctions).rows sphereVertexLayer sphereVertexModelLinkW =
      spherePortLayer := by
  unfold portLayer spherePortLayer
  congr 1

theorem sphereVertexLayerPortLayer :
    ∃ V : VertexLayer sphereW,
      ∃ vlink : VertexModelLink (spherePreparedW sphereJunctions).rows V,
        ∃ O : PortLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V,
          PortModelLink (spherePreparedW sphereJunctions).rows vlink O :=
  exists_vertexLayer_portLayer _

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
