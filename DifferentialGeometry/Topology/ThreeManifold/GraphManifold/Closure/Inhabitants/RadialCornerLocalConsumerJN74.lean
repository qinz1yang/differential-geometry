import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageCornerOpenJN74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageCornerRank74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.Inhabitants.RadialStageGeomJN74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.X135Radial

local instance radialEdgeEndEmpty_CornerConsumerJN74 : IsEmpty radialRows74.edge.EdgeEnd :=
  radialEdgeEnd_isEmpty74

theorem radialCircleProj_isOpenMap74 : IsOpenMap radialCircleBundle.proj :=
  radialCircleBundle.isOpenMap_proj_JN74

theorem radialVertexSide74 {x : carrier.Carrier}
    (hx : x ∈ radialSlims.residualNear radialResidualFace) :
    x ∈ radialSlims.rowSet (radialSlims.residualOwner radialResidualFace) ↔
      radialSlims.residualFn radialResidualFace x ≤ 0 :=
  SlimPiecesV2.vertexSide_JN74 (S := radialSlims) (F := radialResidualFace) hx

theorem radialCornerFacts74_nonempty : Nonempty (CornerCutFacts74 radialFaces74 radialRims74) :=
  exists_cornerCutFacts_JN74 (fun (e : radialRows74.edge.EdgeEnd) => isEmptyElim e)
    (fun (e : radialRows74.edge.EdgeEnd) => isEmptyElim e)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.X135Radial
