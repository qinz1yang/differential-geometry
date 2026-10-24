import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FC39P0AdaptedV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable (J : Junctions sphereW (BoundaryTori.empty sphereW) sphereZeroDomains sphereCuspCores
  sphereSlimPieces sphereEdgeBundle sphereCircleBundle)

def sphereGlobalFacesV2_GGFF : GlobalFaceFunctionsV2 (sphereRowsW J) :=
  (sphereGlobalFacesW J).toV2

def spherePreparedV2_GGFF : PreparedGraphManifoldRows sphereW (BoundaryTori.empty sphereW) :=
  (spherePreparedW J).toV2

theorem spherePrepared_GGFF_rows : (spherePreparedV2_GGFF J).rows = sphereRowsW J :=
  rfl

theorem spherePrepared_GGFF_globalFaces :
    (spherePreparedV2_GGFF J).globalFaces = sphereGlobalFacesV2_GGFF J :=
  rfl

def sphereLabelledCompatibilityV2_GGFF :
    LabelledCornerCompatibilityV2 (spherePreparedV2_GGFF J) sphereEdgeLayer sphereCircleRegion
      sphereRimLayer :=
  (sphereLabelledCompatibilityW J).toV2

def sphereAdaptedEdgeRimDataV2_GGFF :
    AdaptedEdgeRimDataV2 (spherePreparedV2_GGFF J) (sphereSafe J) :=
  (sphereAdaptedEdgeRimData J).toV2

theorem sphereAdaptedEdgeRimData_GGFF_labelled :
    (sphereAdaptedEdgeRimDataV2_GGFF J).labelled = sphereLabelledCompatibilityV2_GGFF J :=
  rfl

theorem sphereGlobalFaces_GGFF_canonical (e : sphereEdgeBundle.EdgeEnd) :
    ∃ V : TopologicalSpace.Opens sphereCircleBaseOpens,
      (V : Set sphereCircleBaseOpens) = circTubeBaseW e ∧ J.rimBase e.1 ∈ V ∧
      ∀ c ∈ V,
        circDefining (circFace.symm (.vertical e.component)) c = -(circTubeChartW e c).1 ∧
          circDefining (circFace.symm (.horizontal (J.horizontal e))) c =
            -(circTubeChartW e c).2 := by
  obtain ⟨V, hV, hmem, hcan⟩ := (sphereGlobalFacesW J).to_canonical_witness e
  exact ⟨V, hV.trans (univ_inter _), hmem, hcan⟩

def sphereJointAdaptedEdgeRimDataV2_GGFF :
    AdaptedEdgeRimDataV2 (spherePreparedV2_GGFF sphereJunctions) (sphereSafe sphereJunctions) :=
  sphereAdaptedEdgeRimDataV2_GGFF sphereJunctions

theorem nonempty_globalFaceFunctions_sphere :
    Nonempty (GlobalFaceFunctionsV2 (sphereRowsW sphereJunctions)) :=
  ⟨sphereGlobalFacesV2_GGFF sphereJunctions⟩

theorem nonempty_labelledCornerCompatibility_sphere :
    Nonempty (LabelledCornerCompatibilityV2 (spherePreparedV2_GGFF sphereJunctions)
      sphereEdgeLayer sphereCircleRegion sphereRimLayer) :=
  ⟨sphereLabelledCompatibilityV2_GGFF sphereJunctions⟩

theorem nonempty_adaptedEdgeRimData_sphere :
    Nonempty (AdaptedEdgeRimDataV2 (spherePreparedV2_GGFF sphereJunctions)
      (sphereSafe sphereJunctions)) :=
  ⟨sphereJointAdaptedEdgeRimDataV2_GGFF⟩

theorem sphereJointAdaptedEdgeRimData_GGFF_handleCount :
    sphereJointAdaptedEdgeRimDataV2_GGFF.edges.handleCount = 2 :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
