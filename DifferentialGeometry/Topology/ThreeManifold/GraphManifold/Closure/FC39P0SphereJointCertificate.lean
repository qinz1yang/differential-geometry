import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereJointArcs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0Strong

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

def sphereJointCertificate : DecompositionCertificate sphereW (BoundaryTori.empty sphereW) :=
  ofLayers sphereVertexLayer sphereEdgeLayer sphereCircleRegion spherePortLayer sphereSeamLayer
    sphereFaceLayer sphereHandleEndLayer sphereRimLayer sphereArcLayer sphereCoverLayer
    sphereVerticalLayer sphereRimRegionLayer sphereProtectionLayer

theorem sphereJointCertificate_rimProduct : sphereJointCertificate.RimProduct :=
  ofLayers_rimProduct_iff.2 sphereRimLayer_rimProduct

def sphereStrongCertificate : StrongCertificate sphereW (BoundaryTori.empty sphereW) :=
  ⟨sphereJointCertificate, sphereJointCertificate_rimProduct⟩

theorem sphereStrongCertificate_handleCount : sphereStrongCertificate.1.handleCount = 2 :=
  rfl

def sphereStrongCertificate_southHandle : Fin sphereStrongCertificate.1.handleCount :=
  (0 : Fin 2)

theorem sphereStrongCertificate_southHandle_eq :
    sphereStrongCertificate.1.handle sphereStrongCertificate_southHandle = cycleS3Handle false :=
  rfl

theorem sphereStrongCertificate_rimProductAt (b : Bool) :
    RimProductAt (sphereStrongCertificate.1.rimChart sphereStrongCertificate_southHandle b)
      (sphereStrongCertificate.1.handle sphereStrongCertificate_southHandle) b :=
  sphereStrongCertificate.2 sphereStrongCertificate_southHandle b

theorem sphereStrongCertificate_counts :
    sphereStrongCertificate.1.circ.cornerCount = 4 ∧ sphereStrongCertificate.1.arcFaceCount = 2 ∧
      sphereStrongCertificate.1.loopFaceCount = 0 ∧ sphereStrongCertificate.1.vertexCount = 3 ∧
      sphereStrongCertificate.1.faceCount = 4 ∧ sphereStrongCertificate.1.sphereSeamCount = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sphereStrongCertificate_circ :
    sphereStrongCertificate.1.circ = sphereJointAdaptedEdgeRimData.circ :=
  rfl

theorem sphereStrongCertificate_handle (h : Fin 2) :
    sphereStrongCertificate.1.handle h = sphereJointAdaptedEdgeRimData.edges.handle h :=
  rfl

theorem sphereStrongCertificate_rimChart (h : Fin 2) (b : Bool) :
    sphereStrongCertificate.1.rimChart h b = sphereJointAdaptedEdgeRimData.rims.rimChart h b :=
  rfl

theorem sphereStrongCertificate_handleCorner (h : Fin 2) (b : Bool) :
    sphereStrongCertificate.1.handleCorner h b = sphereJointAdaptedEdgeRimData.rims.handleCorner h b :=
  rfl

theorem sphereStrongCertificate_vertex (k : Fin 3) :
    sphereStrongCertificate.1.vertex k =
      (spherePreparedW sphereJunctions).rows.rowVertex (sphereVertexModelLinkW.index k) :=
  sphereVertexModelLinkW.vertex_eq k

theorem sphereStrongCertificate_handleEnd (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (sphereStrongCertificate.1.handleEnd h b) =
      sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  sphereHandleEnd_index h b

theorem sphere_handleEndLayer_of_labelled :
    ∃ HE : HandleEndLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
        sphereFaceLayer,
      ∀ h b, sphereVertexModelLinkW.index (HE.handleEnd h b) =
        sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  ⟨sphereHandleEndLayer, sphereHandleEnd_index⟩

theorem sphere_rimRegionLayer_of_labelled :
    RimRegionLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
      sphereJointAdaptedEdgeRimData.circ sphereHandleEndLayer sphereJointAdaptedEdgeRimData.rims :=
  sphereRimRegionLayer

theorem sphere_exists_arcLayer :
    Nonempty (ArcLayer sphereW sphereJointAdaptedEdgeRimData.edges sphereJointAdaptedEdgeRimData.circ
      sphereFaceLayer sphereHandleEndLayer sphereJointAdaptedEdgeRimData.rims) :=
  ⟨sphereArcLayer⟩

theorem sphere_cover_vertical_protection :
    CoverLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
        sphereJointAdaptedEdgeRimData.circ ∧
      VerticalLayer sphereW sphereJointAdaptedEdgeRimData.edges sphereJointAdaptedEdgeRimData.circ ∧
      ProtectionLayer sphereW (BoundaryTori.empty sphereW) sphereJointAdaptedEdgeRimData.edges
        sphereJointAdaptedEdgeRimData.circ sphereSeamLayer sphereJointAdaptedEdgeRimData.rims :=
  ⟨sphereCoverLayer, sphereVerticalLayer, sphereProtectionLayer⟩

theorem sphere_exists_strongCertificate :
    Nonempty (StrongCertificate sphereW (BoundaryTori.empty sphereW)) :=
  ⟨sphereStrongCertificate⟩

def sphereStrongClosedCertificate : StrongClosedCertificate sphereW :=
  sphereStrongCertificate.toClosed

theorem sphereStrongClosedCertificate_rimProduct :
    sphereStrongClosedCertificate.toClosedCertificate.cert.RimProduct :=
  sphereStrongClosedCertificate.rimProduct

theorem sphereStrongCertificate_hint :
    ∀ k, (sphereStrongCertificate.1.vertex k).IsBall →
      (sphereStrongCertificate.1.vertex k).image ⊆ (sphereW.interior : Set sphereW.Carrier) :=
  sphereStrongCertificate.hint

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
