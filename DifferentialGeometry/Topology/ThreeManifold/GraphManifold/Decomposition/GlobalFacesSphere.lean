import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesExist
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceSphere
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereGlobalFaces

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0


theorem sphere_exists_preparedV2_GGFF :
    ∃ Pr : FC39PreparedV2 sphereW (BoundaryTori.empty sphereW), Pr.rows = sphereRowsW sphereJunctions :=
  exists_preparedV2_GGFF (sphereRowsW sphereJunctions)

theorem sphere_generalGlobalFaces_card_GGFF :
    Nat.card DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.nonempty_globalFaceFunctionsV2_sphere_GGFF.some.Face = 4 :=
  (Nat.card_congr DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.nonempty_globalFaceFunctionsV2_sphere_GGFF.some.actualFace).trans
    sphere_circleFace_card_GTR

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
