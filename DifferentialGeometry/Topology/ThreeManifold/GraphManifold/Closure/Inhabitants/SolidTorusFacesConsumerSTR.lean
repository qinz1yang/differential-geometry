import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.Inhabitants.SolidTorusFacesSTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem faces_horizontal_ball_STR (e : rows_STR.edge.EdgeEnd) :
    faces_STR.horizontal e = ballRes_STR :=
  rfl

theorem faces_end_disk_sphere_STR (e : rows_STR.edge.EdgeEnd) :
    rows_STR.edge.disk e.1 ⊆ {p | uW_STR p = 4 / 5} := fun y hy =>
  (Set.ext_iff.1 residualSet_ball_STR y).1 (faces_STR.horizontal_disk e hy)

theorem faces_horizontalDisks_STR : rows_STR.edge.horizontalDisks =
    {p | uW_STR p = 4 / 5 ∧ X135Radial.height p ≤ -(7 / 8 : ℝ)} :=
  horizontalDisks_STR

theorem faces_frontier_STR : frontier (cutChoice_STR ballZeroDomainsL_STR).M₂ =
    {p | uW_STR p = 4 / 5} ∪ {p | X135Radial.height p = -(1 / 4 : ℝ)} :=
  faces_STR.frontier_M2.trans boundaryM2_eq_STR

theorem faces_edgeEnd_nonempty_STR : Nonempty rows_STR.edge.EdgeEnd :=
  ⟨endAt_STR 0 (Or.inl rfl)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
