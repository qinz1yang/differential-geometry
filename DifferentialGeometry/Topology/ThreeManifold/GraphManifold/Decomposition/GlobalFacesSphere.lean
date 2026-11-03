module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesExist
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceSphere
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereGlobalFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem sphere_exists_prepared :
    ∃ Pr : PreparedGraphManifoldRows sphereW (BoundaryTori.empty sphereW), Pr.rows = sphereRowsW sphereJunctions :=
  exists_prepared (sphereRowsW sphereJunctions)

theorem sphere_generalGlobalFaces_card :
    Nat.card DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.nonempty_globalFaceFunctions_sphere.some.Face = 4 :=
  (Nat.card_congr DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.nonempty_globalFaceFunctions_sphere.some.actualFace).trans
    sphere_circleFace_card

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
