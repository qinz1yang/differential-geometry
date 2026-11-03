module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleSolidTorus

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem nonempty_edgeCirclePiece_diffeomorph_solidTorus {W : CompactCarrier.{u}}
    (P : EdgeCirclePiece W) :
    Nonempty (P.piece.Piece ≃ₘ⟮𝓡∂ 3, solidTorusCarrier.{u}.model⟯
      solidTorusCarrier.{u}.Carrier) :=
  (exists_solidTorus_of_edgeCirclePiece P).map Diffeomorph.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
