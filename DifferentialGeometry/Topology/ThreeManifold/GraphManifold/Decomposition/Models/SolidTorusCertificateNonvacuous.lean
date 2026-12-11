module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCertificate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusNonempty

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem certificate_nonvacuous :
    Nonempty (StrongCertificate Wc Models.boundary) ∧
      SolidTorusRows.rows.circle.region.Nonempty ∧
      ∃ e₀ e₁ : SolidTorusRows.rows.edge.EdgeEnd, e₀ ≠ e₁ ∧
        faces.horizontal e₀ = faces.horizontal e₁ ∧
        SolidTorusEdgeBase.qOfBase (rimBase e₀.1).1 = qPlus ∧
        SolidTorusEdgeBase.qOfBase (rimBase e₁.1).1 = qMinus ∧
        Disjoint (SolidTorusRows.rows.edge.rim e₀.1) (SolidTorusRows.rows.edge.rim e₁.1) := by
  exact
    ⟨strongCertificate,
      Exists.imp (fun _ hp => hp.1) region_nonempty,
      Exists.imp (fun _ h =>
        Exists.imp (fun _ hb => ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.1⟩) h)
        corner_incidences⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
