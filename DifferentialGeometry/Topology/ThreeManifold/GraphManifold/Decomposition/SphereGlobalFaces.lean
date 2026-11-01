import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.AdaptedEdgeRim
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

def sphereGlobalFaceFunctions : GlobalFaceFunctionsWithLocalCorners (sphereRowsW J) :=
  (sphereGlobalFacesW J).toWithCorners

def spherePreparedGraphManifoldRows : PreparedGraphManifoldRows sphereW (BoundaryTori.empty sphereW) :=
  (spherePreparedW J).toGraphManifoldRows

theorem spherePrepared_GGFF_rows : (spherePreparedGraphManifoldRows J).rows = sphereRowsW J :=
  rfl

theorem spherePrepared_GGFF_globalFaces :
    (spherePreparedGraphManifoldRows J).globalFaces = sphereGlobalFaceFunctions J :=
  rfl

def sphereLabelledCornerCompatibility :
    CornerCompatibility (spherePreparedGraphManifoldRows J) sphereEdgeLayer sphereCircleRegion
      sphereRimLayer :=
  (sphereLabelledCompatibilityW J).toCornerCompatibility

def spherePreparedAdaptedEdgeRimData :
    AdaptedEdgeRimWithLocalCorners (spherePreparedGraphManifoldRows J) (sphereSafe J) :=
  (sphereAdaptedEdgeRimData J).toAdaptedEdgeRim

theorem sphereAdaptedEdgeRimData_GGFF_labelled :
    (spherePreparedAdaptedEdgeRimData J).labelled = sphereLabelledCornerCompatibility J :=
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

def sphereJointPreparedAdaptedEdgeRimData :
    AdaptedEdgeRimWithLocalCorners (spherePreparedGraphManifoldRows sphereJunctions) (sphereSafe sphereJunctions) :=
  spherePreparedAdaptedEdgeRimData sphereJunctions

theorem nonempty_globalFaceFunctions_sphere :
    Nonempty (GlobalFaceFunctionsWithLocalCorners (sphereRowsW sphereJunctions)) :=
  ⟨sphereGlobalFaceFunctions sphereJunctions⟩

theorem nonempty_labelledCornerCompatibility_sphere :
    Nonempty (CornerCompatibility (spherePreparedGraphManifoldRows sphereJunctions)
      sphereEdgeLayer sphereCircleRegion sphereRimLayer) :=
  ⟨sphereLabelledCornerCompatibility sphereJunctions⟩

theorem nonempty_adaptedEdgeRimData_sphere :
    Nonempty (AdaptedEdgeRimWithLocalCorners (spherePreparedGraphManifoldRows sphereJunctions)
      (sphereSafe sphereJunctions)) :=
  ⟨sphereJointPreparedAdaptedEdgeRimData⟩

theorem sphereJointAdaptedEdgeRimData_GGFF_handleCount :
    sphereJointPreparedAdaptedEdgeRimData.edges.handleCount = 2 :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
