module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCornerPoints
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRims

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem rim_eq_fibre_rimBase (e : rows.edge.EdgeEnd) :
    rows.edge.rim e.1 = rows.circle.fibre (rims.rimBase e.1) :=
  rims.rim_fibre e.1 (rows.edge.frontier_cbase_subset e.2)

theorem rims_rimBase_norm (c : rows.edge.Base) :
    ‖qOfBase (rims.rimBase c).1‖ ^ 2 = 15 / 16 := by
  change ‖qOfBase (rimBase c).1‖ ^ 2 = 15 / 16
  rw [qOfBase_rimBase, norm_sq_qRim]

theorem rims_edge_region : (cutChoice ballZeroDomainsL).edgeSet ∩
    (cutChoice ballZeroDomainsL).M₃ =
      {p | sphereSecondRe p ≤ 4 / 5 ∧ RadialBand.height p = -(7 / 8 : ℝ)} := by
  rw [rims.edge_region]
  ext p
  exact mem_vertical

theorem rims_corner_active (e : rows.edge.EdgeEnd) :
    phiBall (rims.rimBase e.1) = 0 ∧ phiVert (rims.rimBase e.1) = 0 :=
  let h := corner_labels e
  ⟨h.1, h.2.1⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
