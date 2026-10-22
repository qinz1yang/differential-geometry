import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GStrongAssembly
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereJointCertificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GSphereHandleEndRim
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereGlobalFacesV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GHandleEndRimV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GStrongAssemblyV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0RegressionV2

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

def sphereHandleEndLayerV2_GGFF :
    HandleEndLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimDataV2_GGFF.edges
      sphereFaceLayer :=
  sphereJointAdaptedEdgeRimDataV2_GGFF.handleEndLayer_GHR sphereVertexModelLinkW
    sphereSeamFacesLinkW

theorem sphereHandleEndLayerV2_GGFF_eq : sphereHandleEndLayerV2_GGFF = sphereHandleEndLayer_GHR :=
  rfl

theorem sphereHandleEndLayerV2_GGFF_index (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (sphereHandleEndLayerV2_GGFF.handleEnd h b) =
      sphereJointAdaptedEdgeRimDataV2_GGFF.labelled.handleEndOwner h b :=
  sphereJointAdaptedEdgeRimDataV2_GGFF.handleEndLayer_GHR_index sphereVertexModelLinkW
    sphereSeamFacesLinkW h b

theorem sphereHandleEndLayerV2_GGFF_handleEnd (h : Fin 2) (b : Bool) :
    sphereHandleEndLayerV2_GGFF.handleEnd h b = sphereHandleEnd h b :=
  sphereHandleEndLayer_GHR_handleEnd h b

theorem sphere_handleEndLayer_of_labelled_V2_GGFF :
    ∃ HE : HandleEndLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimDataV2_GGFF.edges
        sphereFaceLayer,
      ∀ h b, sphereVertexModelLinkW.index (HE.handleEnd h b) =
        sphereJointAdaptedEdgeRimDataV2_GGFF.labelled.handleEndOwner h b :=
  handleEndLayer_of_labelled_GGFF (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW

theorem sphereRimRegionLayerV2_GGFF :
    RimRegionLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimDataV2_GGFF.edges
      sphereJointAdaptedEdgeRimDataV2_GGFF.circ sphereHandleEndLayer
      sphereJointAdaptedEdgeRimDataV2_GGFF.rims :=
  rimRegionLayer_of_labelled_GGFF (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF sphereVertexLayer
    sphereVertexModelLinkW sphereHandleEndLayer sphereHandleEnd_index

theorem sphere_cover_vertical_protection_V2_GGFF :
    CoverLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimDataV2_GGFF.edges
        sphereJointAdaptedEdgeRimDataV2_GGFF.circ ∧
      VerticalLayer sphereW sphereJointAdaptedEdgeRimDataV2_GGFF.edges
        sphereJointAdaptedEdgeRimDataV2_GGFF.circ ∧
      ProtectionLayer sphereW (BoundaryTori.empty sphereW)
        sphereJointAdaptedEdgeRimDataV2_GGFF.edges sphereJointAdaptedEdgeRimDataV2_GGFF.circ
        sphereSeamLayer sphereJointAdaptedEdgeRimDataV2_GGFF.rims :=
  cover_vertical_protection_GGFF (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW

def sphereStrongCertificateV2_GGFF : StrongCertificate sphereW (BoundaryTori.empty sphereW) :=
  strongCertificateOfLayers_GGFF (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW
    sphereHandleEndLayer sphereRimRegionLayer sphereArcLayer

theorem sphereStrongCertificateV2_GGFF_eq : sphereStrongCertificateV2_GGFF = sphereStrongCertificate :=
  rfl

theorem sphereStrongCertificateV2_GGFF_handleCount :
    sphereStrongCertificateV2_GGFF.1.handleCount = 2 :=
  rfl

theorem sphereStrongCertificateV2_GGFF_handleEnd (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (sphereStrongCertificateV2_GGFF.1.handleEnd h b) =
      sphereJointAdaptedEdgeRimDataV2_GGFF.labelled.handleEndOwner h b :=
  strongCertificateOfLayers_GGFF_handleEnd_index (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW
    sphereHandleEndLayer sphereRimRegionLayer sphereArcLayer h b

theorem sphere_exists_strongCertificate_V2_GGFF :
    Nonempty (StrongCertificate sphereW (BoundaryTori.empty sphereW)) :=
  exists_strongCertificate_of_layers_GGFF (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW
    sphereHandleEndLayer sphereRimRegionLayer sphereArcLayer

theorem sphereRegressionCV2_GGFF (h : Fin 2) (b : Bool) :
    DryCircleLink sphereEdgeBundle sphereCircleBundle sphereCircleRegion ∧
      DryCircleLink sphereEdgeBundle sphereCircleBundle (swapAxesRegion sphereCircleRegion) ∧
      Nonempty (RimChartLayer sphereW sphereEdgeLayer (swapAxesRegion sphereCircleRegion)) ∧
      (¬ ∀ {p}, p ∈ (sphereRimLayer.swap.rimChart h b).source →
        (sphereRimLayer.swap.rimChart h b p ∈ sphereSlimPieces.rowSet
            ((sphereLabelledCompatibilityV2_GGFF sphereJunctions).handleEndOwner h b) ↔
          p.2.2 ≤ 0)) ∧
      IsEmpty (LabelledCornerCompatibilityV2 (spherePreparedV2_GGFF sphereJunctions)
        sphereEdgeLayer (swapAxesRegion sphereCircleRegion) sphereRimLayer.swap) :=
  regressionC_projected_GGFF sphereRimLayer (sphereLabelledCompatibilityV2_GGFF sphereJunctions)
    h b _ 1 (circRim_vertex_side sphereJunctions h b)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
