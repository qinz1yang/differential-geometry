module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCores
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall

theorem ballZeroDomains_count : ballZeroDomains.count = 1 := rfl

theorem ball_zero_cusp_disjoint :
    ∀ (i : Fin ballZeroDomains.count) (b : Fin 1),
      Disjoint (range (ballZeroDomains.piece i).map)
        (range (RadialBand.radialCuspCores.piece b).map) := by
  intro i b
  have hb : b = 0 := Subsingleton.elim b 0
  subst hb
  exact ball_cusp_disjoint

theorem ball_sublevel :
    range (ballZeroDomains.piece (0 : Fin 1)).map =
        {p | ballZeroDomains.ratio (0 : Fin 1) p ≤ 0} ∧
      pieceBoundary (ballZeroDomains.piece (0 : Fin 1)) =
        {p | ballZeroDomains.ratio (0 : Fin 1) p = 0} :=
  ⟨ballZeroDomains.range_eq (0 : Fin 1), ballZeroDomains.boundary_eq (0 : Fin 1)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall
