module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.EmbeddedPieces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W : CompactCarrier.{u}}

def pieceFoldOfCutSystem (S : EmbeddedCutSystem W .withBoundary) (j : Fin S.count) :
    PieceFold W where
  Piece := S.Piece j
  charts := S.charts j
  manifold := S.manifold j
  compact := S.compact j
  hausdorff := S.hausdorff j
  secondCountable := S.secondCountable j
  connected := S.connected j
  map := S.map j
  smooth := S.smooth j
  mfderiv_bijective := S.mfderiv_bijective j

theorem pieceFoldOfCutSystem_map (S : EmbeddedCutSystem W .withBoundary) (j : Fin S.count) :
    (pieceFoldOfCutSystem S j).map = S.map j :=
  rfl

theorem iUnion_range_pieceFoldOfCutSystem (S : EmbeddedCutSystem W .withBoundary) :
    ⋃ j, range (pieceFoldOfCutSystem S j).map = univ :=
  S.covers

theorem isClosed_iUnion_range_pieceFold {m : ℕ} (P : Fin m → PieceFold W) :
    IsClosed (⋃ k, range (P k).map) :=
  isClosed_iUnion_of_finite fun k => (P k).isClosed_range

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
