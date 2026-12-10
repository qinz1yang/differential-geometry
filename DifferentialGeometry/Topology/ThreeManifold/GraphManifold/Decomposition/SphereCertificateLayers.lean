module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleEndRimLayers
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereHandleEndRim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificateLayers
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Regression
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornerFunctions
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereGlobalFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointCertificate

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def spherePreparedHandleEndLayer :
    HandleEndLayer sphereW sphereVertexLayer sphereJointPreparedAdaptedEdgeRimData.edges
      sphereFaceLayer :=
  sphereJointPreparedAdaptedEdgeRimData.handleEndLayer sphereVertexModelLinkW
    sphereSeamFacesLinkW

theorem spherePreparedHandleEndLayer_eq_adapted : spherePreparedHandleEndLayer = sphereAdaptedHandleEndLayer :=
  rfl

theorem spherePreparedHandleEndLayer_index (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (spherePreparedHandleEndLayer.handleEnd h b) =
      sphereJointPreparedAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  sphereJointPreparedAdaptedEdgeRimData.handleEndLayer_index_eq_handleEndOwner sphereVertexModelLinkW
    sphereSeamFacesLinkW h b

theorem spherePreparedHandleEndLayer_handleEnd (h : Fin 2) (b : Bool) :
    spherePreparedHandleEndLayer.handleEnd h b = sphereHandleEnd h b :=
  sphereAdaptedHandleEndLayer_handleEnd h b

theorem sphere_handleEndLayer_of_labelled_prepared :
    ∃ HE : HandleEndLayer sphereW sphereVertexLayer sphereJointPreparedAdaptedEdgeRimData.edges
        sphereFaceLayer,
      ∀ h b, sphereVertexModelLinkW.index (HE.handleEnd h b) =
        sphereJointPreparedAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  handleEndLayer_of_adaptedEdgeRim (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW

theorem spherePreparedRimRegionLayer :
    RimRegionLayer sphereW sphereVertexLayer sphereJointPreparedAdaptedEdgeRimData.edges
      sphereJointPreparedAdaptedEdgeRimData.circ sphereHandleEndLayer
      sphereJointPreparedAdaptedEdgeRimData.rims :=
  rimRegionLayer_of_adaptedEdgeRim (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW sphereHandleEndLayer
    (fun h b => Equiv.apply_symm_apply _
      (sphereJointPreparedAdaptedEdgeRimData.labelled.handleEndOwner h b))

theorem sphere_prepared_cover_vertical_protection :
    CoverLayer sphereW sphereVertexLayer sphereJointPreparedAdaptedEdgeRimData.edges
        sphereJointPreparedAdaptedEdgeRimData.circ ∧
      VerticalLayer sphereW sphereJointPreparedAdaptedEdgeRimData.edges
        sphereJointPreparedAdaptedEdgeRimData.circ ∧
      ProtectionLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW)
        sphereJointPreparedAdaptedEdgeRimData.edges sphereJointPreparedAdaptedEdgeRimData.circ
        sphereSeamLayer sphereJointPreparedAdaptedEdgeRimData.rims :=
  cover_vertical_protection_of_adaptedEdgeRim (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW

def spherePreparedStrongCertificate : StrongCertificate sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) :=
  strongCertificateOfLayersWithCorners (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData sphereVertexLayer
    sphereVertexModelLinkW spherePortLayer sphereSeamLayer sphereFaceLayer sphereSeamFacesLinkW
    sphereHandleEndLayer sphereRimRegionLayer sphereArcLayer

theorem spherePreparedStrongCertificate_eq : spherePreparedStrongCertificate = sphereStrongCertificate :=
  rfl

theorem spherePreparedStrongCertificate_handleCount :
    spherePreparedStrongCertificate.1.handleCount = 2 :=
  rfl

theorem spherePreparedStrongCertificate_handleEnd (h : Fin 2) (b : Bool) :
    sphereVertexModelLinkW.index (spherePreparedStrongCertificate.1.handleEnd h b) =
      sphereJointPreparedAdaptedEdgeRimData.labelled.handleEndOwner h b :=
  strongCertificateOfLayersWithCorners_handleEnd_index (spherePreparedGraphManifoldRows sphereJunctions)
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
