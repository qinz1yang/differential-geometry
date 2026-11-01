import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleEndRimLayers
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereHandleEndRim
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificateLayers
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SwappedAxesObstruction
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereGlobalFaces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointCertificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SphereG

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def sphereHandleEndLayerV2_GGFF :
    HandleEndLayer sphereW sphereVertexLayer sphereJointPreparedAdaptedEdgeRimData.edges
      sphereFaceLayer :=
  sphereJointPreparedAdaptedEdgeRimData.handleEndLayer sphereVertexModelLinkW
    sphereSeamFacesLinkW

theorem sphereHandleEndLayer_GGFF_eq : sphereHandleEndLayerV2_GGFF = sphereHandleEndLayer_GHR :=
  rfl

theorem sphereHandleEndLayer_GGFF_index (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (sphereHandleEndLayerV2_GGFF.handleEnd h b) =
      sphereJointPreparedAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  sphereJointPreparedAdaptedEdgeRimData.handleEndLayer_GHR_index sphereVertexModelLinkW
    sphereSeamFacesLinkW h b

theorem sphereHandleEndLayer_GGFF_handleEnd (h : Fin 2) (b : Bool) :
    sphereHandleEndLayerV2_GGFF.handleEnd h b = sphereHandleEnd h b :=
  sphereHandleEndLayer_GHR_handleEnd h b

theorem sphere_handleEndLayer_of_labelled_V2_GGFF :
    ∃ HE : HandleEndLayer sphereW sphereVertexLayer sphereJointPreparedAdaptedEdgeRimData.edges
        sphereFaceLayer,
      ∀ h b, sphereVertexModelLinkW.index (HE.handleEnd h b) =
        sphereJointPreparedAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  handleEndLayer_of_adaptedEdgeRim (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW

theorem sphereRimRegionLayerV2_GGFF :
    RimRegionLayer sphereW sphereVertexLayer sphereJointPreparedAdaptedEdgeRimData.edges
      sphereJointPreparedAdaptedEdgeRimData.circ sphereHandleEndLayer
      sphereJointPreparedAdaptedEdgeRimData.rims :=
  rimRegionLayer_of_adaptedEdgeRim (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW sphereHandleEndLayer sphereHandleEnd_index

theorem sphere_cover_vertical_protection_V2_GGFF :
    CoverLayer sphereW sphereVertexLayer sphereJointPreparedAdaptedEdgeRimData.edges
        sphereJointPreparedAdaptedEdgeRimData.circ ∧
      VerticalLayer sphereW sphereJointPreparedAdaptedEdgeRimData.edges
        sphereJointPreparedAdaptedEdgeRimData.circ ∧
      ProtectionLayer sphereW (BoundaryTori.empty sphereW)
        sphereJointPreparedAdaptedEdgeRimData.edges sphereJointPreparedAdaptedEdgeRimData.circ
        sphereSeamLayer sphereJointPreparedAdaptedEdgeRimData.rims :=
  cover_vertical_protection_of_adaptedEdgeRim (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW

def sphereStrongCertificateV2_GGFF : StrongCertificate sphereW (BoundaryTori.empty sphereW) :=
  strongCertificateOfLayersWithCorners (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW
    sphereHandleEndLayer sphereRimRegionLayer sphereArcLayer

theorem sphereStrongCertificate_GGFF_eq : sphereStrongCertificateV2_GGFF = sphereStrongCertificate :=
  rfl

theorem sphereStrongCertificate_GGFF_handleCount :
    sphereStrongCertificateV2_GGFF.1.handleCount = 2 :=
  rfl

theorem sphereStrongCertificate_GGFF_handleEnd (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (sphereStrongCertificateV2_GGFF.1.handleEnd h b) =
      sphereJointPreparedAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  strongCertificateOfLayers_GGFF_handleEnd_index (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW
    sphereHandleEndLayer sphereRimRegionLayer sphereArcLayer h b

theorem sphereRegression (h : Fin 2) (b : Bool) :
    DryCircleLink sphereEdgeBundle sphereCircleBundle sphereCircleRegion ∧
      DryCircleLink sphereEdgeBundle sphereCircleBundle (swapAxesRegion sphereCircleRegion) ∧
      Nonempty (RimChartLayer sphereW sphereEdgeLayer (swapAxesRegion sphereCircleRegion)) ∧
      (¬ ∀ {p}, p ∈ (sphereRimLayer.swap.rimChart h b).source →
        (sphereRimLayer.swap.rimChart h b p ∈ sphereSlimPieces.rowSet
            ((sphereLabelledCornerCompatibility sphereJunctions).handleEndOwner h b) ↔
          p.2.2 ≤ 0)) ∧
      IsEmpty (CornerCompatibility (spherePreparedGraphManifoldRows sphereJunctions)
        sphereEdgeLayer (swapAxesRegion sphereCircleRegion) sphereRimLayer.swap) :=
  swapped_axes_corner_compatibility_empty_and_dryCircleLink sphereRimLayer (sphereLabelledCornerCompatibility sphereJunctions)
    h b _ 1 (circRim_vertex_side sphereJunctions h b)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
