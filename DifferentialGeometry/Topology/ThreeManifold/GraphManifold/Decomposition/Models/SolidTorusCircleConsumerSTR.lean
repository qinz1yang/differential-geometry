import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCircleFactsSTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

abbrev circleBundle : CircleBundle Wc :=
  circleBundle74 (stageGeometry ballZeroDomainsL) (cutChoice ballZeroDomainsL)
    circleFacts

theorem circleBundle_region :
    circleBundle.region = {p | sphereSecondRe p ≤ 4 / 5 ∧ -(7 / 8 : ℝ) ≤ RadialBand.height p ∧
      RadialBand.height p ≤ -(1 / 4 : ℝ)} :=
  ((cutChoice ballZeroDomainsL).region_circleBundle74_eq_M₃ circleFacts).trans
    M3_eq

theorem circleBundle_cbase_compact : IsCompact circleBundle.cbase :=
  circleBundle.cbase_compact

theorem circleBundle_proper {K : Set circleBundle.Base} (hK : IsCompact K) :
    IsCompact (Subtype.val '' (circleBundle.proj ⁻¹' K) : Set Wc.Carrier) :=
  circleBundle.proj_proper hK

theorem circleBundle_neighborhood_top (c : circleBundle.Base) :
    circleBundle.neighborhood c = ⊤ :=
  eq_top_iff.mpr fun _ _ => trivial

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusSTR
