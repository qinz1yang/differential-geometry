import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRegionsSTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem ball_sublevel :
    range (ballZeroDomainsL.piece (0 : Fin 1)).map =
        {p | ballZeroDomainsL.ratio (0 : Fin 1) p ≤ 0} ∧
      pieceBoundary (ballZeroDomainsL.piece (0 : Fin 1)) =
        {p | ballZeroDomainsL.ratio (0 : Fin 1) p = 0} :=
  ⟨ballZeroDomainsL.range_eq (0 : Fin 1), ballZeroDomainsL.boundary_eq (0 : Fin 1)⟩

theorem regions :
    (cutChoice ballZeroDomainsL).M₂ = M1set ∧
      (cutChoice ballZeroDomainsL).edgeSet =
        {p | sphereSecondRe p ≤ 4 / 5 ∧ RadialBand.height p ≤ -(7 / 8 : ℝ)} ∧
      (cutChoice ballZeroDomainsL).M₃ =
        {p | sphereSecondRe p ≤ 4 / 5 ∧ -(7 / 8 : ℝ) ≤ RadialBand.height p ∧
          RadialBand.height p ≤ -(1 / 4 : ℝ)} :=
  ⟨M2_eq, edgeSet_eq, M3_eq⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTR
