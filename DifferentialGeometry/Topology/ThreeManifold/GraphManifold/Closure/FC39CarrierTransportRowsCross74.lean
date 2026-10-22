import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39CarrierTransportRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39CarrierTransportJunctionsCross74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39CarrierTransportEdgeModelsCross74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

attribute [local instance] diskChartsBase_FC39P0 diskChartsEdges_FC39P0

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}

def FC39RowsV2.transportCross74 (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} (Rw : FC39RowsV2 W₀ E) :
    FC39RowsV2 W₁ (E.transport74 e) where
  zero := Rw.zero.mapCarrier74 e
  cusp := Rw.cusp.mapCarrier74 e
  slim := Rw.slim.mapCarrier74 e
  edge := Rw.edge.mapCarrierCross74 e
  edgeModels := Rw.edgeModels.mapCarrierCross74 e
  circle := Rw.circle.mapCarrier74 e
  junctions := Rw.junctions.mapCarrierCross74 e
  labelledTubes := Rw.labelledTubes.mapCarrierCross74 e

section Projections

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) {E : BoundaryTori W₀ n}
  (Rw : FC39RowsV2 W₀ E)

theorem FC39RowsV2.transportCross74_zero :
    (Rw.transportCross74 e).zero = Rw.zero.mapCarrier74 e :=
  rfl

theorem FC39RowsV2.transportCross74_cusp :
    (Rw.transportCross74 e).cusp = Rw.cusp.mapCarrier74 e :=
  rfl

theorem FC39RowsV2.transportCross74_slim :
    (Rw.transportCross74 e).slim = Rw.slim.mapCarrier74 e :=
  rfl

theorem FC39RowsV2.transportCross74_edge :
    (Rw.transportCross74 e).edge = Rw.edge.mapCarrierCross74 e :=
  rfl

theorem FC39RowsV2.transportCross74_circle :
    (Rw.transportCross74 e).circle = Rw.circle.mapCarrier74 e :=
  rfl

theorem FC39RowsV2.transportCross74_junctions :
    (Rw.transportCross74 e).junctions = Rw.junctions.mapCarrierCross74 e :=
  rfl

theorem FC39RowsV2.transportCross74_sets :
    (⋃ i, range ((Rw.transportCross74 e).zero.piece i).map) =
        e '' ⋃ i, range (Rw.zero.piece i).map ∧
      (Rw.transportCross74 e).slim.union = e '' Rw.slim.union ∧
      (Rw.transportCross74 e).edge.edgePiece = e '' Rw.edge.edgePiece ∧
      (Rw.transportCross74 e).circle.region = e '' Rw.circle.region ∧
      regionM1 (Rw.transportCross74 e).zero (Rw.transportCross74 e).cusp =
        e '' regionM1 Rw.zero Rw.cusp ∧
      regionM2 (Rw.transportCross74 e).slim = e '' regionM2 Rw.slim ∧
      regionM3 (Rw.transportCross74 e).slim (Rw.transportCross74 e).edge =
        e '' regionM3 Rw.slim Rw.edge ∧
      (Rw.transportCross74 e).slim.boundaryM2 = e '' Rw.slim.boundaryM2 :=
  ⟨Rw.zero.mapCarrier74_union e, Rw.slim.mapCarrier74_union e,
    EdgeBundle.mapCarrierCross74_edgePiece e Rw.edge, Rw.circle.mapCarrier74_region e,
    regionM1_mapCarrier74 e Rw.zero Rw.cusp, regionM2_mapCarrier74 e Rw.slim,
    regionM3_mapCarrierCross74 e Rw.slim Rw.edge, boundaryM2_mapCarrier74 e Rw.slim⟩

end Projections

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
