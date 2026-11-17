module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportEdgeModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportTubes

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

def Rows.transport74 (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n} (Rw : Rows W₀ E) :
    Rows W₁ (E.transport74 e) where
  zero := Rw.zero.mapCarrier e
  cusp := Rw.cusp.mapCarrier e
  slim := Rw.slim.mapCarrier e
  edge := Rw.edge.mapCarrier e hk
  edgeModels := Rw.edgeModels.mapCarrier e hk
  circle := Rw.circle.mapCarrier e
  junctions := Rw.junctions.mapCarrier e hk
  labelledTubes := Rw.labelledTubes.mapCarrier e hk

section Projections

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (hk : W₀.kind = W₁.kind)
  {E : BoundaryTori W₀ n} (Rw : Rows W₀ E)

theorem Rows.transport74_zero :
    (Rw.transport74 e hk).zero = Rw.zero.mapCarrier e :=
  rfl

theorem Rows.transport74_cusp :
    (Rw.transport74 e hk).cusp = Rw.cusp.mapCarrier e :=
  rfl

theorem Rows.transport74_slim :
    (Rw.transport74 e hk).slim = Rw.slim.mapCarrier e :=
  rfl

theorem Rows.transport74_edge :
    (Rw.transport74 e hk).edge = Rw.edge.mapCarrier e hk :=
  rfl

theorem Rows.transport74_circle :
    (Rw.transport74 e hk).circle = Rw.circle.mapCarrier e :=
  rfl

theorem Rows.transport74_junctions :
    (Rw.transport74 e hk).junctions = Rw.junctions.mapCarrier e hk :=
  rfl

theorem Rows.transport74_sets :
    (⋃ i, range ((Rw.transport74 e hk).zero.piece i).map) =
        e '' ⋃ i, range (Rw.zero.piece i).map ∧
      (Rw.transport74 e hk).slim.union = e '' Rw.slim.union ∧
      (Rw.transport74 e hk).edge.edgePiece = e '' Rw.edge.edgePiece ∧
      (Rw.transport74 e hk).circle.region = e '' Rw.circle.region ∧
      zeroCuspComplement (Rw.transport74 e hk).zero (Rw.transport74 e hk).cusp =
        e '' zeroCuspComplement Rw.zero Rw.cusp ∧
      slimExcisedRegion (Rw.transport74 e hk).slim = e '' slimExcisedRegion Rw.slim ∧
      edgeExcisedRegion (Rw.transport74 e hk).slim (Rw.transport74 e hk).edge =
        e '' edgeExcisedRegion Rw.slim Rw.edge ∧
      (Rw.transport74 e hk).slim.residualBoundary = e '' Rw.slim.residualBoundary :=
  ⟨Rw.zero.mapCarrier_union e, Rw.slim.mapCarrier_union e,
    EdgeBundle.mapCarrier_edgePiece e hk Rw.edge, Rw.circle.mapCarrier_region e,
    zeroCuspComplement_mapCarrier e Rw.zero Rw.cusp, slimExcisedRegion_mapCarrier e Rw.slim,
    edgeExcisedRegion_mapCarrier e hk Rw.slim Rw.edge, residualBoundary_mapCarrier e Rw.slim⟩

end Projections

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
