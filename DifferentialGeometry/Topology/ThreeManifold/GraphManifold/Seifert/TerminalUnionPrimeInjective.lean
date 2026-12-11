module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.VertexGroupInjectiveClosed

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.BlockedPresentation



variable {Q : ConnectedClosedOrientedManifold.{u} 3}

theorem injective_seamTorus_of_isGood (B : BlockedPresentation (Geometrization.carrier Q))
    (hB : B.IsGood) (k : Fin B.base.pairing.count) (t : Torus) :
    Function.Injective (FundamentalGroup.map (B.base.seamTorus k) t) :=
  B.base.injective_seamTorus_of_ports B.base.externalCount_eq_zero
    (B.pieceBoundaryTori_incompressible_of_isGood hB) k t

theorem injective_piece_of_isGood (B : BlockedPresentation (Geometrization.carrier Q))
    (hB : B.IsGood) (i : Fin B.base.components.count) (x : B.base.components.piece i) :
    Function.Injective (FundamentalGroup.map (B.base.pieceToCarrier i) x) :=
  B.base.injective_piece_of_ports B.base.externalCount_eq_zero
    (B.pieceBoundaryTori_incompressible_of_isGood hB) i x

theorem injective_pieceInterior_of_isGood (B : BlockedPresentation (Geometrization.carrier Q))
    (hB : B.IsGood) (i : Fin B.base.components.count)
    (x : B.base.cutCarrier.pieceInterior (B.base.components.piece i)) :
    Function.Injective (FundamentalGroup.map (B.base.pieceInteriorToCarrier i) x) :=
  B.base.injective_pieceInterior_of_ports B.base.externalCount_eq_zero
    (B.pieceBoundaryTori_incompressible_of_isGood hB) i x

theorem ports_ne_zero_of_pairing_pos (B : BlockedPresentation (Geometrization.carrier Q))
    (hn : 0 < B.base.pairing.count) (i : Fin B.base.components.count) : (B.data i).ports ≠ 0 :=
  fun h => by
    have := (B.unique_block_of_ports_eq_zero i h).2
    omega

theorem injective_freePort_of_isGood {W : CompactCarrier.{u}} (B : BlockedPresentation W)
    (hB : B.IsGood) (i : Fin B.base.components.count) (r : Fin (B.data i).ports)
    (x : Torus) :
    Function.Injective (FundamentalGroup.map
      ((B.block i).presentation.external.boundaryMap ((B.block i).free r)) x) :=
  ((B.block i).isGoodBlock_iff.mp (hB i)) r x



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.BlockedPresentation
