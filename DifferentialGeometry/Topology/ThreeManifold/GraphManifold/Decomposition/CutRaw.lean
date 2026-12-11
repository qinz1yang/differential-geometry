module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CutSystem
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.LocalRawFaces

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace RegularCutData

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : RegularCutData W E)

theorem nonempty_rawGraphPresentation_component (j : Fin D.count) {X : CompactCarrier.{u}}
    (G : Geometrization.GraphPresentation.RawGraphPresentation X) (e : X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ (D.piece j).Piece) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (D.toTorusPresentation.Component j)) := by
  have : ConnectedSpace X.Carrier := e.symm.surjective.connectedSpace e.symm.continuous
  exact Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph G (e.trans (D.pieceDiffeomorph j))

end RegularCutData

theorem exists_rawGraphPresentation_of_regularCutData {W : CompactCarrier.{u}} {n : ℕ}
    {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : RegularCutData W E)
    (hpiece : ∀ j, ∃ X : CompactCarrier.{u}, Nonempty (Geometrization.GraphPresentation.RawGraphPresentation X) ∧
      Nonempty (X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ (D.piece j).Piece)) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  choose X hG he using hpiece
  exact exists_rawGraphPresentation_of_rawPieces D.toTorusPresentation fun j =>
    (D.nonempty_rawGraphPresentation_component j (hG j).some (he j).some).some

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
