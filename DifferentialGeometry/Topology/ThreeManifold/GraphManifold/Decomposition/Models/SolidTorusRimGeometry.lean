module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCornerPoints
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRims

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem rim_eq_fibre_rimBase (e : SolidTorusRows.rows.edge.EdgeEnd) :
    SolidTorusRows.rows.edge.rim e.1 = SolidTorusRows.rows.circle.fibre (SolidTorusRims.rims.rimBase e.1) :=
  SolidTorusRims.rims.rim_fibre e.1 (SolidTorusRows.rows.edge.frontier_cbase_subset e.2)

theorem rims_rimBase_norm (c : SolidTorusRows.rows.edge.Base) :
    ‖SolidTorusEdgeBase.qOfBase (SolidTorusRims.rims.rimBase c).1‖ ^ 2 = 15 / 16 := by
  change ‖SolidTorusEdgeBase.qOfBase (rimBase c).1‖ ^ 2 = 15 / 16
  rw [qOfBase_rimBase, norm_sq_qRim]

theorem rims_edge_region : (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).edgeSet ∩
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₃ =
      {p | sphereSecondRe p ≤ 4 / 5 ∧ Models.height p = -(7 / 8 : ℝ)} := by
  rw [SolidTorusRims.rims.edge_region]
  ext p
  exact mem_vertical

theorem rims_corner_active (e : SolidTorusRows.rows.edge.EdgeEnd) :
    phiBall (SolidTorusRims.rims.rimBase e.1) = 0 ∧ phiVert (SolidTorusRims.rims.rimBase e.1) = 0 :=
  let h := corner_labels e
  ⟨h.1, h.2.1⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
