import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFacesSTR
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFrontierSTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem faces_horizontal_ball (e : rows.edge.EdgeEnd) :
    faces.horizontal e = ballRes :=
  rfl

theorem faces_end_disk_sphere (e : rows.edge.EdgeEnd) :
    rows.edge.disk e.1 ⊆ {p | sphereSecondRe p = 4 / 5} := fun y hy =>
  (Set.ext_iff.1 residualSet_ball y).1 (faces.horizontal_disk e hy)

theorem faces_horizontalDisks : rows.edge.horizontalDisks =
    {p | sphereSecondRe p = 4 / 5 ∧ RadialBand.height p ≤ -(7 / 8 : ℝ)} :=
  horizontalDisks

theorem faces_edgeEnd_nonempty : Nonempty rows.edge.EdgeEnd :=
  ⟨endAt 0 (Or.inl rfl)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTR
