import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GGlobalFacesExist
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereGlobalFacesV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GTraceSphere

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem sphere_exists_globalFaceFunctionsV2_GGFF :
    Nonempty (GlobalFaceFunctionsV2 (sphereRowsW sphereJunctions)) :=
  exists_globalFaceFunctions_GGFF (sphereRowsW sphereJunctions)

theorem sphere_exists_preparedV2_GGFF :
    ∃ Pr : FC39PreparedV2 sphereW (BoundaryTori.empty sphereW), Pr.rows = sphereRowsW sphereJunctions :=
  exists_preparedV2_GGFF (sphereRowsW sphereJunctions)

theorem sphere_generalGlobalFaces_card_GGFF :
    Nat.card sphere_exists_globalFaceFunctionsV2_GGFF.some.Face = 4 :=
  (Nat.card_congr sphere_exists_globalFaceFunctionsV2_GGFF.some.actualFace).trans
    sphere_circleFace_card_GTR

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
