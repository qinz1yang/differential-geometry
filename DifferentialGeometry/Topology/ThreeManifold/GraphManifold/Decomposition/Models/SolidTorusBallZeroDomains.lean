module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCores
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBallZeroDomains

theorem ballZeroDomains_count : SolidTorusBall.ballZeroDomains.count = 1 := rfl

theorem ball_zero_cusp_disjoint :
    ∀ (i : Fin SolidTorusBall.ballZeroDomains.count) (b : Fin 1),
      Disjoint (range (SolidTorusBall.ballZeroDomains.piece i).map)
        (range (RadialTorusCores.radialCuspCores.piece b).map) := by
  intro i b
  have hb : b = 0 := Subsingleton.elim b 0
  subst hb
  exact SolidTorusBall.ball_cusp_disjoint

theorem ball_sublevel :
    range (SolidTorusBall.ballZeroDomains.piece (0 : Fin 1)).map =
        {p | SolidTorusBall.ballZeroDomains.ratio (0 : Fin 1) p ≤ 0} ∧
      pieceBoundary (SolidTorusBall.ballZeroDomains.piece (0 : Fin 1)) =
        {p | SolidTorusBall.ballZeroDomains.ratio (0 : Fin 1) p = 0} :=
  ⟨SolidTorusBall.ballZeroDomains.range_eq (0 : Fin 1), SolidTorusBall.ballZeroDomains.boundary_eq (0 : Fin 1)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBallZeroDomains
