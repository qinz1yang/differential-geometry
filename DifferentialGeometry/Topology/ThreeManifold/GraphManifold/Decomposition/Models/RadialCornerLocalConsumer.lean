import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerOpen
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerRank74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialStageGeom

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

local instance radialEdgeEndEmpty_CornerConsumerJN74 : IsEmpty radialRows74.edge.EdgeEnd :=
  radialEdgeEnd_isEmpty74

theorem radialCircleProj_isOpenMap74 : IsOpenMap radialCircleBundle.proj :=
  radialCircleBundle.isOpenMap_proj_JN74

theorem radialVertexSide74 {x : carrier.Carrier}
    (hx : x ∈ radialSlims.residualNear radialResidualFace) :
    x ∈ radialSlims.rowSet (radialSlims.residualOwner radialResidualFace) ↔
      radialSlims.residualFn radialResidualFace x ≤ 0 :=
  SlimPieces.vertexSide (S := radialSlims) (F := radialResidualFace) hx

theorem radialCornerFacts74_nonempty : Nonempty (CornerCutFacts74 radialFaces74 radialRims74) :=
  exists_cornerCutFacts (fun (e : radialRows74.edge.EdgeEnd) => isEmptyElim e)
    (fun (e : radialRows74.edge.EdgeEnd) => isEmptyElim e)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
