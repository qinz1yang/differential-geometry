import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLoopInhabitant74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageSphereInhabitant74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

def sphereRows74 : Rows zeroW (BoundaryTori.empty zeroW) :=
  rowsOfStageGeometry74 sphereStageGeometry74 sphereCutChoice74 sphereCutGeometry74

theorem sphereRows74_link :
    sphereRows74.zero = zeroDomains ∧ sphereRows74.edge.edgePiece = ∅ ∧
      sphereRows74.circle.region = ∅ :=
  let L := rowsOfStageGeometry74_link sphereStageGeometry74 sphereCutChoice74 sphereCutGeometry74
  ⟨L.zeroSlim.zero_eq,
    L.edge.edge_piece.trans
      (slimOnly74_edgeSet zeroDomains zeroCusps (SlimStage74.empty zeroW) sphereCutChoice74),
    L.circle.circle_region.trans
      (slimOnly74_circleRegion zeroDomains zeroCusps (SlimStage74.empty zeroW) sphereCutChoice74)⟩

theorem sphereStage_strongCertificate_74 :
    Nonempty (StrongCertificate zeroW (BoundaryTori.empty zeroW)) :=
  exists_strongCertificate_of_rows sphereRows74

def slimLoopRows74 : Rows slimWc (BoundaryTori.empty slimWc) :=
  rowsOfStageGeometry74 slimLoopStageGeometry74 slimLoopCutChoice74 slimLoopCutGeometry74

theorem slimLoopRows74_link : slimLoopRows74.slim.count = 1 ∧ slimLoopRows74.slim.union = univ ∧
    slimLoopRows74.edge.edgePiece = ∅ ∧ slimLoopRows74.circle.region = ∅ :=
  let L := rowsOfStageGeometry74_link slimLoopStageGeometry74 slimLoopCutChoice74
    slimLoopCutGeometry74
  ⟨rfl, L.zeroSlim.slim_union.trans slimLoopCutChoice74_slimSet,
    L.edge.edge_piece.trans (slimOnly74_edgeSet slimZero slimCusps slimLoopStage74
      slimLoopCutChoice74),
    L.circle.circle_region.trans (slimOnly74_circleRegion slimZero slimCusps slimLoopStage74
      slimLoopCutChoice74)⟩

theorem slimLoopStage_strongCertificate_74 :
    Nonempty (StrongCertificate slimWc (BoundaryTori.empty slimWc)) :=
  exists_strongCertificate_of_rows slimLoopRows74

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
