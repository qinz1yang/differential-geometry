module

public import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledGoodness
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PieceInteriorSurjective
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.VertexGroupInjective

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open scoped Topology ContinuousMap

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

variable {W : CompactCarrier.{u}} (G : TorusPresentation W)

theorem pieceInteriorToCarrier_eq_pieceToCarrier_comp (i : Fin G.components.count) :
    G.pieceInteriorToCarrier i = (G.pieceToCarrier i).comp (G.pieceInteriorToPiece i) :=
  ContinuousMap.ext fun x => congrArg G.cutMap (rfl : x.1 = x.1)

theorem injective_pieceInteriorToPiece_of_ports (hext : G.externalCount = 0)
    (hports : ∀ i, (G.pieceBoundaryTori i).incompressible) (i : Fin G.components.count)
    (x : G.cutCarrier.pieceInterior (G.components.piece i)) :
    Function.Injective (FundamentalGroup.map (G.pieceInteriorToPiece i) x) := by
  apply DifferentialGeometry.Topology.injective_inner_of_composite (G.pieceInteriorToPiece i)
    (G.pieceToCarrier i) x
  rw [← G.pieceInteriorToCarrier_eq_pieceToCarrier_comp i]
  exact G.injective_pieceInterior_of_ports hext hports i x

theorem injective_piece_of_ports (hext : G.externalCount = 0)
    (hports : ∀ i, (G.pieceBoundaryTori i).incompressible) (i : Fin G.components.count)
    (x : G.components.piece i) :
    Function.Injective (FundamentalGroup.map (G.pieceToCarrier i) x) := by
  let y := G.pieceInwardEndpoint i x
  have hy : Function.Injective
      (FundamentalGroup.map (G.pieceToCarrier i) (G.pieceInteriorToPiece i y)) := by
    apply DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_comp_right (G.pieceInteriorToPiece i)
      (G.pieceToCarrier i) y (G.surjective_pieceInteriorToPiece i y)
    rw [← G.pieceInteriorToCarrier_eq_pieceToCarrier_comp i]
    exact G.injective_pieceInterior_of_ports hext hports i y
  exact (DifferentialGeometry.Topology.injective_fundamentalGroup_map_iff_of_path (G.pieceToCarrier i)
    ((G.pieceInwardHomotopy i).evalAt x)).mpr hy

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation
