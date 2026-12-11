module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable (J : Junctions sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) sphereZeroDomains sphereCuspCores
  sphereSlimPieces sphereEdgeBundle sphereCircleBundle)

def sphereGlobalFaceFunctions : GlobalFaceFunctionsWithLocalCorners (sphereRowsW J) :=
  (sphereGlobalFacesW J).toWithCorners

def spherePreparedGraphManifoldRows : PreparedGraphManifoldRows sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) :=
  (spherePreparedW J).toGraphManifoldRows



def sphereLabelledCornerCompatibility :
    CornerCompatibility (spherePreparedGraphManifoldRows J) sphereEdgeLayer sphereCircleRegion
      sphereRimLayer :=
  (sphereLabelledCompatibilityW J).toCornerCompatibility

def spherePreparedAdaptedEdgeRimData :
    AdaptedEdgeRimWithLocalCorners (spherePreparedGraphManifoldRows J) (sphereSafe J) :=
  (sphereAdaptedEdgeRimData J).toAdaptedEdgeRim


theorem sphereGlobalFaces_canonicalWitness (e : sphereEdgeBundle.EdgeEnd) :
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


end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
