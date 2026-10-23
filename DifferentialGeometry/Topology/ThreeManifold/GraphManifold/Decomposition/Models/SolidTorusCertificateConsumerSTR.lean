import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCertificateSTR
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusNonemptySTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem certificate_nonvacuous_STR :
    Nonempty (StrongCertificate Wc X135Radial.boundary) ∧
      rows_STR.circle.region.Nonempty ∧
      ∃ e₀ e₁ : rows_STR.edge.EdgeEnd, e₀ ≠ e₁ ∧
        faces_STR.horizontal e₀ = faces_STR.horizontal e₁ ∧
        qOfBase_STR (rimBase_STR e₀.1).1 = qPlus_STR ∧
        qOfBase_STR (rimBase_STR e₁.1).1 = qMinus_STR ∧
        Disjoint (rows_STR.edge.rim e₀.1) (rows_STR.edge.rim e₁.1) := by
  exact
    ⟨strongCertificate_STR,
      Exists.imp (fun _ hp => hp.1) region_nonempty_STR,
      Exists.imp (fun _ h =>
        Exists.imp (fun _ hb => ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.1⟩) h)
        corner_incidences_STR⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
