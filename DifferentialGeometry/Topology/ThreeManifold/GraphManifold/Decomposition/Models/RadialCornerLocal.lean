module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerOpen
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CornerRankDescent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialStageGeom

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

theorem radialCircleProj_isOpenMap : IsOpenMap radialCircleBundle.proj :=
  radialCircleBundle.isOpenMap_proj

theorem radialRowSet_iff_residualFn_nonpos_of_mem_residualNear {x : carrier.Carrier}
    (hx : x ∈ RadialTorusSlimCores.radialSlims.residualNear radialResidualFace) :
    x ∈ RadialTorusSlimCores.radialSlims.rowSet (RadialTorusSlimCores.radialSlims.residualOwner radialResidualFace) ↔
      RadialTorusSlimCores.radialSlims.residualFn radialResidualFace x ≤ 0 :=
  SlimPieces.vertexSide (S := RadialTorusSlimCores.radialSlims) (F := radialResidualFace) hx

theorem radialCut_cornerFacts_nonempty : Nonempty (CornerCutFacts radialCutFaces radialCutRims) :=
  exists_cornerCutFacts (fun (e : radialCutRows.edge.EdgeEnd) => isEmptyElim e)
    (fun (e : radialCutRows.edge.EdgeEnd) => isEmptyElim e)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
