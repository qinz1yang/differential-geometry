import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCores
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBallSTI

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI

theorem ballZeroDomains_count_STI : ballZeroDomains_STI.count = 1 := rfl

theorem ball_zero_cusp_disjoint_STI :
    ∀ (i : Fin ballZeroDomains_STI.count) (b : Fin 1),
      Disjoint (range (ballZeroDomains_STI.piece i).map)
        (range (X135Radial.radialCuspCores.piece b).map) := by
  intro i b
  have hb : b = 0 := Subsingleton.elim b 0
  subst hb
  exact ball_cusp_disjoint_STI

theorem ball_sublevel_STI :
    range (ballZeroDomains_STI.piece (0 : Fin 1)).map =
        {p | ballZeroDomains_STI.ratio (0 : Fin 1) p ≤ 0} ∧
      pieceBoundary (ballZeroDomains_STI.piece (0 : Fin 1)) =
        {p | ballZeroDomains_STI.ratio (0 : Fin 1) p = 0} :=
  ⟨ballZeroDomains_STI.range_eq (0 : Fin 1), ballZeroDomains_STI.boundary_eq (0 : Fin 1)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI
