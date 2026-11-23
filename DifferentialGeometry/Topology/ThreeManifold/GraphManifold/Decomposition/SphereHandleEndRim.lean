module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleEndRim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointWide

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem sphereLabelFace_face_eq_residualSet (h : Fin 2) (b : Bool) :
    sphereFaceLayer.face (sphereLabelFace (edgeEndLabel (h, b))) =
      (spherePreparedW sphereJunctions).rows.slim.residualSet
        ((spherePreparedW sphereJunctions).rows.junctions.horizontal
          (sphereJointAdaptedEdgeRimData.labelled.edgeLink.endOfHandle h b)) :=
  sphereJointAdaptedEdgeRimData.face_handleFace_eq_residualSet sphereVertexModelLinkW
    sphereSeamFacesLinkW sphereHandleEndLayer h b

theorem sphereLabelFace_existsUnique_residualSet (h : Fin 2) (b : Bool) :
    ∃! f : Fin sphereFaceLayer.faceCount,
      sphereVertexModelLinkW.index (sphereFaceLayer.faceOwner f) =
          sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b ∧
        sphereFaceLayer.face f = (spherePreparedW sphereJunctions).rows.slim.residualSet
          ((spherePreparedW sphereJunctions).rows.junctions.horizontal
            (sphereJointAdaptedEdgeRimData.labelled.edgeLink.endOfHandle h b)) :=
  sphereJointAdaptedEdgeRimData.existsUnique_face_residualSet sphereVertexModelLinkW
    sphereSeamFacesLinkW sphereHandleEndLayer h b

theorem eq_sphereLabelFace_of_meet (h : Fin 2) (b : Bool) {f : Fin sphereFaceLayer.faceCount}
    (hown : sphereVertexModelLinkW.index (sphereFaceLayer.faceOwner f) =
      sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b)
    (hmeet : (sphereFaceLayer.face f ∩ (spherePreparedW sphereJunctions).rows.slim.residualSet
      ((spherePreparedW sphereJunctions).rows.junctions.horizontal
        (sphereJointAdaptedEdgeRimData.labelled.edgeLink.endOfHandle h b))).Nonempty) :
    f = sphereLabelFace (edgeEndLabel (h, b)) :=
  sphereJointAdaptedEdgeRimData.eq_handleFace_of_meet sphereVertexModelLinkW sphereSeamFacesLinkW
    sphereHandleEndLayer h b hown hmeet

def sphereAdaptedHandleEndLayer :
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

theorem sphereAdaptedHandleEndLayer_index (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (sphereAdaptedHandleEndLayer.handleEnd h b) =
      sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  sphereJointAdaptedEdgeRimData.handleEndLayer_index_eq_handleEndOwner sphereVertexModelLinkW
    sphereSeamFacesLinkW h b

theorem sphereAdaptedHandleEndLayer_handleEnd (h : Fin 2) (b : Bool) :
    sphereAdaptedHandleEndLayer.handleEnd h b = sphereHandleEnd h b :=
  sphereVertexModelLinkW.index.injective
    ((sphereAdaptedHandleEndLayer_index h b).trans (Equiv.apply_symm_apply _ _).symm)

theorem sphereAdaptedHandleEndLayer_face (h : Fin 2) (b : Bool) :
    sphereFaceLayer.face (sphereAdaptedHandleEndLayer.handleFace h b) =
      (spherePreparedW sphereJunctions).rows.slim.residualSet
        ((spherePreparedW sphereJunctions).rows.junctions.horizontal
          (sphereJointAdaptedEdgeRimData.labelled.edgeLink.endOfHandle h b)) :=
  sphereJointAdaptedEdgeRimData.handleEndLayer_face_eq_residualSet sphereVertexModelLinkW
    sphereSeamFacesLinkW h b

theorem sphereAdaptedHandleEndLayer_kind (h : Fin 2) (b : Bool) :
    sphereFaceLayer.faceKind (sphereAdaptedHandleEndLayer.handleFace h b) = .partitioned :=
  sphereAdaptedHandleEndLayer.handleFace_kind h b

theorem sphereAdaptedHandleEndLayer_handleFace (h : Fin 2) (b : Bool) :
    sphereAdaptedHandleEndLayer.handleFace h b = sphereLabelFace (edgeEndLabel (h, b)) := by
  refine (sphereLabelFace_existsUnique_residualSet h b).unique ?_ ?_
  · exact ⟨(congrArg sphereVertexModelLinkW.index
      (sphereAdaptedHandleEndLayer.handleFace_owner h b)).trans (sphereAdaptedHandleEndLayer_index h b),
      sphereAdaptedHandleEndLayer_face h b⟩
  · refine ⟨?_, sphereLabelFace_face_eq_residualSet h b⟩
    rw [← sphereHandleEnd_eq]
    exact Equiv.apply_symm_apply _ _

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

theorem sphereRimRegionLayer_of_adapted :
    RimRegionLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
      sphereJointAdaptedEdgeRimData.circ sphereAdaptedHandleEndLayer
      sphereJointAdaptedEdgeRimData.rims :=
  rimRegionLayer_of_labelled (spherePreparedW sphereJunctions) (sphereSafe sphereJunctions)
    sphereJointAdaptedEdgeRimData sphereVertexLayer sphereVertexModelLinkW sphereAdaptedHandleEndLayer
    sphereAdaptedHandleEndLayer_index

theorem sphereAdaptedRimRegionLayer :
    RimRegionLayer sphereW sphereVertexLayer sphereJointAdaptedEdgeRimData.edges
      sphereJointAdaptedEdgeRimData.circ sphereHandleEndLayer sphereJointAdaptedEdgeRimData.rims :=
  rimRegionLayer_of_labelled (spherePreparedW sphereJunctions) (sphereSafe sphereJunctions)
    sphereJointAdaptedEdgeRimData sphereVertexLayer sphereVertexModelLinkW sphereHandleEndLayer
    (fun h b => Equiv.apply_symm_apply _
      (sphereJointAdaptedEdgeRimData.labelled.handleEndOwner h b))

theorem sphereAdaptedHandleEndLayer_handleCount :
    sphereJointAdaptedEdgeRimData.edges.handleCount = 2 :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
