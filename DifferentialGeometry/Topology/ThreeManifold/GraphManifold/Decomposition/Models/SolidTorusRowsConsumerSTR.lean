import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRowsSTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem rows_slim_count_STR : rows_STR.slimPieces.count = 0 := rfl

theorem rows_edge_components_STR :
    rows_STR.edgeModels.intervalCount = 1 ∧ rows_STR.edgeModels.circleCount = 0 :=
  ⟨rfl, rfl⟩

theorem cover_pointwise_STR (p : Wc.Carrier) :
    4 / 5 ≤ uW_STR p ∨ -(1 / 4 : ℝ) ≤ X135Radial.height p ∨
      (uW_STR p ≤ 4 / 5 ∧ X135Radial.height p ≤ -(1 / 4 : ℝ)) := by
  rcases le_total (4 / 5 : ℝ) (uW_STR p) with hu | hu
  · exact Or.inl hu
  · rcases le_total (-(1 / 4 : ℝ)) (X135Radial.height p) with hh | hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ⟨hu, hh⟩)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
