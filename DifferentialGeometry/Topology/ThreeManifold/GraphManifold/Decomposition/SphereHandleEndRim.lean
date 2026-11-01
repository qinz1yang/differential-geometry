import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleEndRim
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleFaceResidualSphere

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def sphereHandleEndLayer_GHR :
    HandleEndLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges sphereFaceLayer :=
  sphereJointAdaptedEdgeRimData.handleEndLayer sphereVertexModelLinkW sphereSeamFacesLinkW

theorem sphere_handleEndLayer_of_labelled :
    ∃ HE : HandleEndLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
        sphereFaceLayer,
      ∀ h b, sphereVertexModelLinkW.index (HE.handleEnd h b) =
        sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  handleEndLayer_of_labelled (spherePreparedW sphereJunctions) (sphereSafe sphereJunctions)
    sphereJointAdaptedEdgeRimData sphereVertexLayer sphereVertexModelLinkW spherePortLayer
    sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW

theorem sphereHandleEndLayer_GHR_index (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (sphereHandleEndLayer_GHR.handleEnd h b) =
      sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  sphereJointAdaptedEdgeRimData.handleEndLayer_GHR_index sphereVertexModelLinkW
    sphereSeamFacesLinkW h b

theorem sphereHandleEndLayer_GHR_handleEnd (h : Fin 2) (b : Bool) :
    sphereHandleEndLayer_GHR.handleEnd h b = sphereHandleEnd h b :=
  sphereVertexModelLinkW.index.injective
    ((sphereHandleEndLayer_GHR_index h b).trans (sphereHandleEnd_index h b).symm)

theorem sphereHandleEndLayer_GHR_face (h : Fin 2) (b : Bool) :
    sphereFaceLayer.face (sphereHandleEndLayer_GHR.handleFace h b) =
      (spherePreparedW sphereJunctions).rows.slim.residualSet
        ((spherePreparedW sphereJunctions).rows.junctions.horizontal
          (sphereJointAdaptedEdgeRimData.labelled.edgeLink.endOfHandle h b)) :=
  sphereJointAdaptedEdgeRimData.handleEndLayer_GHR_face sphereVertexModelLinkW
    sphereSeamFacesLinkW h b

theorem sphereHandleEndLayer_GHR_kind (h : Fin 2) (b : Bool) :
    sphereFaceLayer.faceKind (sphereHandleEndLayer_GHR.handleFace h b) = .partitioned :=
  sphereHandleEndLayer_GHR.handleFace_kind h b

theorem sphereHandleEndLayer_GHR_handleFace (h : Fin 2) (b : Bool) :
    sphereHandleEndLayer_GHR.handleFace h b = sphereLabelFace (edgeEndLabel (h, b)) := by
  refine (sphereLabelFace_existsUnique_residualSet h b).unique ?_ ?_
  · exact ⟨(congrArg sphereVertexModelLinkW.index
      (sphereHandleEndLayer_GHR.handleFace_owner h b)).trans (sphereHandleEndLayer_GHR_index h b),
      sphereHandleEndLayer_GHR_face h b⟩
  · refine ⟨?_, sphereLabelFace_face_eq_residualSet h b⟩
    rw [← sphereHandleEnd_eq]
    exact sphereHandleEnd_index h b

theorem sphere_handleEndLayer_rimRegionLayer :
    ∃ HE : HandleEndLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
        sphereFaceLayer,
      (∀ h b, sphereVertexModelLinkW.index (HE.handleEnd h b) =
        sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b) ∧
        RimRegionLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
          sphereJointAdaptedEdgeRimData.circ HE sphereJointAdaptedEdgeRimData.rims :=
  exists_handleEndLayer_rimRegionLayer_of_prepared (spherePreparedW sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW

theorem sphereRimRegionLayer_of_GHR :
    RimRegionLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
      sphereJointAdaptedEdgeRimData.circ sphereHandleEndLayer_GHR
      sphereJointAdaptedEdgeRimData.rims :=
  rimRegionLayer_of_labelled (spherePreparedW sphereJunctions) (sphereSafe sphereJunctions)
    sphereJointAdaptedEdgeRimData sphereVertexLayer sphereVertexModelLinkW sphereHandleEndLayer_GHR
    sphereHandleEndLayer_GHR_index

theorem sphereRimRegionLayer_GHR :
    RimRegionLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
      sphereJointAdaptedEdgeRimData.circ sphereHandleEndLayer sphereJointAdaptedEdgeRimData.rims :=
  rimRegionLayer_of_labelled (spherePreparedW sphereJunctions) (sphereSafe sphereJunctions)
    sphereJointAdaptedEdgeRimData sphereVertexLayer sphereVertexModelLinkW sphereHandleEndLayer
    sphereHandleEnd_index

theorem sphereHandleEndLayer_GHR_handleCount :
    sphereJointAdaptedEdgeRimData.edges.handleCount = 2 :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
