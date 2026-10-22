import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.Inhabitants.RadialStageGeomJN74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageTubes74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GFinalClosed

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.X135Radial

def radialJunctions74 :=
  junctions_of_actual_decomposition74 radialStage74 radialCut74 radialGeometry74

def radialTubes74 : LabelledCornerTubes radialJunctions74 :=
  labelledCornerTubes_of_actual_decomposition74 radialStage74 radialCut74 radialGeometry74

theorem radialRows74_assembled :
    ∃ Rw : FC39RowsV2 carrier boundary, StageRowsLink74 radialStage74 radialCut74 Rw :=
  rows_of_smooth_stage_geometry74 radialStage74 radialCut74 radialGeometry74

theorem radialRows74_edgePiece :
    radialRows74.edge.edgePiece = {p : carrier.Carrier | height p ≤ -(3 / 4 : ℝ)} := by
  rw [← radial_edge_height]
  exact edgePiece_ofBundles74 radialZeros radialCuspCores radialSlimStage74 radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialK3_74 radialK3_74 radialK3_74_compact
    radialK3_74_compact (inter_univ _).symm radialReq74 (disjoint_empty _)

theorem radialRows74_edgePiece_nonempty : radialRows74.edge.edgePiece.Nonempty := by
  rw [radialRows74_edgePiece]
  exact ⟨edgeFibreAt 1 (closedCellCenter 2), edgeCoreFibreAt_height 1 (closedCellCenter 2)⟩

theorem radialStage_strongCertificate_74 : Nonempty (StrongCertificate carrier boundary) := by
  obtain ⟨Rw, -⟩ := radialRows74_assembled
  exact exists_strongCertificate_of_rows_GFIN Rw

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.X135Radial
