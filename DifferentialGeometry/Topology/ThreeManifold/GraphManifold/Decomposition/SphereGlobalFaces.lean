import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FC39P0AdaptedV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable (J : JunctionsV2 sphereW (BoundaryTori.empty sphereW) sphereZeroDomains sphereCuspCores
  sphereSlimPieces sphereEdgeBundle sphereCircleBundle)

def sphereGlobalFacesV2_GGFF : GlobalFaceFunctionsV2 (sphereRowsW J) :=
  (sphereGlobalFacesW J).toV2

def spherePreparedV2_GGFF : FC39PreparedV2 sphereW (BoundaryTori.empty sphereW) :=
  (spherePreparedW J).toV2

theorem spherePreparedV2_GGFF_rows : (spherePreparedV2_GGFF J).rows = sphereRowsW J :=
  rfl

theorem spherePreparedV2_GGFF_globalFaces :
    (spherePreparedV2_GGFF J).globalFaces = sphereGlobalFacesV2_GGFF J :=
  rfl

def sphereLabelledCompatibilityV2_GGFF :
    LabelledCornerCompatibilityV2 (spherePreparedV2_GGFF J) sphereEdgeLayer sphereCircleRegion
      sphereRimLayer :=
  (sphereLabelledCompatibilityW J).toV2

def sphereAdaptedEdgeRimDataV2_GGFF :
    AdaptedEdgeRimDataV2 (spherePreparedV2_GGFF J) (sphereSafe J) :=
  (sphereAdaptedEdgeRimData J).toV2

theorem sphereAdaptedEdgeRimDataV2_GGFF_labelled :
    (sphereAdaptedEdgeRimDataV2_GGFF J).labelled = sphereLabelledCompatibilityV2_GGFF J :=
  rfl

theorem sphereGlobalFacesV2_GGFF_canonical (e : sphereEdgeBundle.EdgeEnd) :
    ∃ V : TopologicalSpace.Opens sphereCircleBaseOpens,
      (V : Set sphereCircleBaseOpens) = circTubeBaseW e ∧ J.rimBase e.1 ∈ V ∧
      ∀ c ∈ V,
        circDefining (circActualFace.symm (.vertical e.component)) c = -(circTubeChartW e c).1 ∧
          circDefining (circActualFace.symm (.horizontal (J.horizontal e))) c =
            -(circTubeChartW e c).2 := by
  obtain ⟨V, hV, hmem, hcan⟩ := (sphereGlobalFacesW J).toV2_canonical_witness e
  exact ⟨V, hV.trans (univ_inter _), hmem, hcan⟩

def sphereJointAdaptedEdgeRimDataV2_GGFF :
    AdaptedEdgeRimDataV2 (spherePreparedV2_GGFF sphereJunctions) (sphereSafe sphereJunctions) :=
  sphereAdaptedEdgeRimDataV2_GGFF sphereJunctions

theorem nonempty_globalFaceFunctionsV2_sphere_GGFF :
    Nonempty (GlobalFaceFunctionsV2 (sphereRowsW sphereJunctions)) :=
  ⟨sphereGlobalFacesV2_GGFF sphereJunctions⟩

theorem nonempty_labelledCornerCompatibilityV2_sphere_GGFF :
    Nonempty (LabelledCornerCompatibilityV2 (spherePreparedV2_GGFF sphereJunctions)
      sphereEdgeLayer sphereCircleRegion sphereRimLayer) :=
  ⟨sphereLabelledCompatibilityV2_GGFF sphereJunctions⟩

theorem nonempty_adaptedEdgeRimDataV2_sphere_GGFF :
    Nonempty (AdaptedEdgeRimDataV2 (spherePreparedV2_GGFF sphereJunctions)
      (sphereSafe sphereJunctions)) :=
  ⟨sphereJointAdaptedEdgeRimDataV2_GGFF⟩

theorem sphereJointAdaptedEdgeRimDataV2_GGFF_handleCount :
    sphereJointAdaptedEdgeRimDataV2_GGFF.edges.handleCount = 2 :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
