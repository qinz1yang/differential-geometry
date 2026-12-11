module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopConfiguration
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimOnlyCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ConfigurationRowsLinks

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ConfigurationRows

def sphereRows : Rows zeroW (Geometrization.GraphPresentation.BoundaryTori.empty zeroW) :=
  rowsOfDecompositionGeometry sphereStageGeometry sphereCutChoice sphereCutGeometry

theorem sphereRows_link :
    sphereRows.zero = zeroDomains ∧ sphereRows.edge.edgePiece = ∅ ∧
      sphereRows.circle.region = ∅ :=
  let L := rowsOfDecompositionGeometry_link sphereStageGeometry sphereCutChoice sphereCutGeometry
  ⟨L.zeroSlim.zero_eq,
    L.edge.edge_piece.trans
      (slimOnly_edgeSet_eq_empty zeroDomains zeroCusps (SlimSubmersion.empty zeroW) sphereCutChoice),
    L.circle.circle_region.trans
      (slimOnly_circleRegion_eq_empty zeroDomains zeroCusps (SlimSubmersion.empty zeroW) sphereCutChoice)⟩

theorem sphereStage_strongCertificate :
    Nonempty (StrongCertificate zeroW (Geometrization.GraphPresentation.BoundaryTori.empty zeroW)) :=
  exists_strongCertificate_of_rows sphereRows

def slimLoopRows : Rows slimWc (Geometrization.GraphPresentation.BoundaryTori.empty slimWc) :=
  rowsOfDecompositionGeometry slimLoopDecompositionGeometry slimLoopCutChoice slimLoopCutGeometry

theorem slimLoopRows_link : slimLoopRows.slim.count = 1 ∧ slimLoopRows.slim.union = univ ∧
    slimLoopRows.edge.edgePiece = ∅ ∧ slimLoopRows.circle.region = ∅ :=
  let L := rowsOfDecompositionGeometry_link slimLoopDecompositionGeometry slimLoopCutChoice
    slimLoopCutGeometry
  ⟨rfl, L.zeroSlim.slim_union.trans slimLoopCutChoice_slimSet,
    L.edge.edge_piece.trans (slimOnly_edgeSet_eq_empty slimZero slimCusps slimLoopSubmersion
      slimLoopCutChoice),
    L.circle.circle_region.trans (slimOnly_circleRegion_eq_empty slimZero slimCusps slimLoopSubmersion
      slimLoopCutChoice)⟩

theorem slimLoopStage_strongCertificate :
    Nonempty (StrongCertificate slimWc (Geometrization.GraphPresentation.BoundaryTori.empty slimWc)) :=
  exists_strongCertificate_of_rows slimLoopRows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ConfigurationRows
