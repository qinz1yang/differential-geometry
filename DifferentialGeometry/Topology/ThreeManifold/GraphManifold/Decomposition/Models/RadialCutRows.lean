module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialStageGeom

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

def radialCutJunctions :=
  junctionsOfCutGeometry radialStage radialCut radialCutGeometry

def radialCutTubes : LabelledCornerTubes radialCutJunctions :=
  labelledCornerTubesOfCutGeometry radialStage radialCut radialCutGeometry

theorem radialCutRows_exists :
    ∃ Rw : Rows carrier boundary, RowsDecompositionLink radialStage radialCut Rw :=
  rows_of_smooth_stage_geometry74 radialStage radialCut radialCutGeometry

theorem radialCutRows_edgePiece :
    radialCutRows.edge.edgePiece = {p : carrier.Carrier | height p ≤ -(3 / 4 : ℝ)} := by
  rw [← radial_edge_height]
  exact edgePiece_ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)

theorem radialCutRows_edgePiece_nonempty : radialCutRows.edge.edgePiece.Nonempty := by
  rw [radialCutRows_edgePiece]
  exact ⟨edgeFibreAt 1 (closedCellCenter 2), edgeCoreFibreAt_height 1 (closedCellCenter 2)⟩

theorem radialStage_hasCertificate : Nonempty (StrongCertificate carrier boundary) := by
  obtain ⟨Rw, -⟩ := radialCutRows_exists
  exact exists_strongCertificate_of_rows Rw

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
