import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCircleFactsSTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

abbrev circleBundle_STR : CircleBundle Wc :=
  circleBundle74 (stageGeometry_STR ballZeroDomainsL_STR) (cutChoice_STR ballZeroDomainsL_STR)
    circleFacts_STR

theorem circleBundle_region_STR :
    circleBundle_STR.region = {p | uW_STR p ≤ 4 / 5 ∧ -(7 / 8 : ℝ) ≤ X135Radial.height p ∧
      X135Radial.height p ≤ -(1 / 4 : ℝ)} :=
  ((cutChoice_STR ballZeroDomainsL_STR).region_circleBundle74_eq_M₃ circleFacts_STR).trans
    M3_eq_STR

theorem circleBundle_cbase_compact_STR : IsCompact circleBundle_STR.cbase :=
  circleBundle_STR.cbase_compact

theorem circleBundle_proper_STR {K : Set circleBundle_STR.Base} (hK : IsCompact K) :
    IsCompact (Subtype.val '' (circleBundle_STR.proj ⁻¹' K) : Set Wc.Carrier) :=
  circleBundle_STR.proj_proper_JN74 hK

theorem circleBundle_neighborhood_top_STR (c : circleBundle_STR.Base) :
    circleBundle_STR.neighborhood c = ⊤ :=
  eq_top_iff.mpr fun _ _ => trivial

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
