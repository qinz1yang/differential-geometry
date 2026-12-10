module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCircleCut

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

abbrev circleBundle : CircleBundle Wc :=
  circleBundleOfCut (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL) (SolidTorusEdgeBase.cutChoice ballZeroDomainsL)
    circleFacts

theorem circleBundle_region :
    circleBundle.region = {p | sphereSecondRe p ≤ 4 / 5 ∧ -(7 / 8 : ℝ) ≤ Models.height p ∧
      Models.height p ≤ -(1 / 4 : ℝ)} :=
  ((SolidTorusEdgeBase.cutChoice ballZeroDomainsL).region_circleBundleOfCut_eq_M₃ circleFacts).trans
    regionThree_eq_sphereSecondRe_le_and_height_mem_Icc

theorem circleBundle_cbase_compact : IsCompact circleBundle.cbase :=
  circleBundle.cbase_compact

theorem circleBundle_proper {K : Set circleBundle.Base} (hK : IsCompact K) :
    IsCompact (Subtype.val '' (circleBundle.proj ⁻¹' K) : Set Wc.Carrier) :=
  circleBundle.proj_proper hK

theorem circleBundle_neighborhood_top (c : circleBundle.Base) :
    circleBundle.neighborhood c = ⊤ :=
  eq_top_iff.mpr fun _ _ => trivial

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
