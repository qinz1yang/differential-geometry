module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportEdgeModelsCrossKind
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportJunctionsCrossKind

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

attribute [local instance] diskChartsBase diskChartsEdges

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}

def Rows.transportCrossKind (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} (Rw : Rows W₀ E) :
    Rows W₁ (E.transport74 e) where
  zero := Rw.zero.mapCarrier e
  cusp := Rw.cusp.mapCarrier e
  slim := Rw.slim.mapCarrier e
  edge := Rw.edge.mapCarrierCrossKind e
  edgeModels := Rw.edgeModels.mapCarrierCrossKind e
  circle := Rw.circle.mapCarrier e
  junctions := Rw.junctions.mapCarrierCrossKind e
  labelledTubes := Rw.labelledTubes.mapCarrierCrossKind e

section Projections

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) {E : BoundaryTori W₀ n}
  (Rw : Rows W₀ E)

theorem Rows.transportCrossKind_zero :
    (Rw.transportCrossKind e).zero = Rw.zero.mapCarrier e :=
  rfl

theorem Rows.transportCrossKind_cusp :
    (Rw.transportCrossKind e).cusp = Rw.cusp.mapCarrier e :=
  rfl

theorem Rows.transportCrossKind_slim :
    (Rw.transportCrossKind e).slim = Rw.slim.mapCarrier e :=
  rfl

theorem Rows.transportCrossKind_edge :
    (Rw.transportCrossKind e).edge = Rw.edge.mapCarrierCrossKind e :=
  rfl

theorem Rows.transportCrossKind_circle :
    (Rw.transportCrossKind e).circle = Rw.circle.mapCarrier e :=
  rfl

theorem Rows.transportCrossKind_junctions :
    (Rw.transportCrossKind e).junctions = Rw.junctions.mapCarrierCrossKind e :=
  rfl

theorem Rows.transportCrossKind_sets :
    (⋃ i, range ((Rw.transportCrossKind e).zero.piece i).map) =
        e '' ⋃ i, range (Rw.zero.piece i).map ∧
      (Rw.transportCrossKind e).slim.union = e '' Rw.slim.union ∧
      (Rw.transportCrossKind e).edge.edgePiece = e '' Rw.edge.edgePiece ∧
      (Rw.transportCrossKind e).circle.region = e '' Rw.circle.region ∧
      zeroCuspComplement (Rw.transportCrossKind e).zero (Rw.transportCrossKind e).cusp =
        e '' zeroCuspComplement Rw.zero Rw.cusp ∧
      slimExcisedRegion (Rw.transportCrossKind e).slim = e '' slimExcisedRegion Rw.slim ∧
      edgeExcisedRegion (Rw.transportCrossKind e).slim (Rw.transportCrossKind e).edge =
        e '' edgeExcisedRegion Rw.slim Rw.edge ∧
      (Rw.transportCrossKind e).slim.residualBoundary = e '' Rw.slim.residualBoundary :=
  ⟨Rw.zero.mapCarrier_union e, Rw.slim.mapCarrier_union e,
    EdgeBundle.mapCarrierCrossKind_edgePiece e Rw.edge, Rw.circle.mapCarrier_region e,
    zeroCuspComplement_mapCarrier e Rw.zero Rw.cusp, slimExcisedRegion_mapCarrier e Rw.slim,
    edgeExcisedRegion_mapCarrierCrossKind e Rw.slim Rw.edge, residualBoundary_mapCarrier e Rw.slim⟩

end Projections

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
