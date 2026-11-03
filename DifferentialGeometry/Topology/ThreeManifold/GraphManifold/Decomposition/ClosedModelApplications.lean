module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ClosedModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace PieceFold

variable {W : CompactCarrier.{u}} (P : PieceFold W)

def toCarrier : CompactCarrier.{u} where
  kind := .withBoundary
  Carrier := P.Piece
  charts := P.charts
  smooth := P.manifold
  hausdorff := P.hausdorff
  compact := P.compact
  secondCountable := P.secondCountable
  orientation := P.pullbackOrientation

instance connectedSpace_toCarrier : ConnectedSpace P.toCarrier.Carrier :=
  P.connected

theorem exists_closedModel_of_boundary_eq_empty (h : (𝓡∂ 3).boundary P.Piece = ∅) :
    ∃ (Q : ConnectedClosedOrientedManifold.{u} 3) (ident : P.Piece ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Q.Carrier),
      ident.preservesOrientation P.pullbackOrientation Q.orientation :=
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold.exists_closedModel_of_boundary_eq_empty P.toCarrier h

end PieceFold

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
