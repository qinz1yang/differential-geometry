import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleFaceResidual
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointWide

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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
