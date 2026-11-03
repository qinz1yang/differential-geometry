module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRows

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem rows_slim_count : rows.slimPieces.count = 0 := rfl

theorem rows_edge_components :
    rows.edgeModels.intervalCount = 1 ∧ rows.edgeModels.circleCount = 0 :=
  ⟨rfl, rfl⟩

theorem cover_pointwise (p : Wc.Carrier) :
    4 / 5 ≤ sphereSecondRe p ∨ -(1 / 4 : ℝ) ≤ RadialBand.height p ∨
      (sphereSecondRe p ≤ 4 / 5 ∧ RadialBand.height p ≤ -(1 / 4 : ℝ)) := by
  rcases le_total (4 / 5 : ℝ) (sphereSecondRe p) with hu | hu
  · exact Or.inl hu
  · rcases le_total (-(1 / 4 : ℝ)) (RadialBand.height p) with hh | hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ⟨hu, hh⟩)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
