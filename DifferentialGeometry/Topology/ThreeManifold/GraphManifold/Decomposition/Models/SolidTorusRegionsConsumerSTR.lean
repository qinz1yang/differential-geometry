import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRegionsSTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem ball_sublevel_STR :
    range (ballZeroDomainsL_STR.piece (0 : Fin 1)).map =
        {p | ballZeroDomainsL_STR.ratio (0 : Fin 1) p ≤ 0} ∧
      pieceBoundary (ballZeroDomainsL_STR.piece (0 : Fin 1)) =
        {p | ballZeroDomainsL_STR.ratio (0 : Fin 1) p = 0} :=
  ⟨ballZeroDomainsL_STR.range_eq (0 : Fin 1), ballZeroDomainsL_STR.boundary_eq (0 : Fin 1)⟩

theorem regions_STR :
    (cutChoice_STR ballZeroDomainsL_STR).M₂ = M1set_STR ∧
      (cutChoice_STR ballZeroDomainsL_STR).edgeSet =
        {p | uW_STR p ≤ 4 / 5 ∧ X135Radial.height p ≤ -(7 / 8 : ℝ)} ∧
      (cutChoice_STR ballZeroDomainsL_STR).M₃ =
        {p | uW_STR p ≤ 4 / 5 ∧ -(7 / 8 : ℝ) ≤ X135Radial.height p ∧
          X135Radial.height p ≤ -(1 / 4 : ℝ)} :=
  ⟨M2_eq_STR, edgeSet_eq_STR, M3_eq_STR⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
