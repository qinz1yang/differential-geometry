module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem modelBoundaryFace_eq_of_isPreconnected {W : CompactCarrier.{u}}
    {P : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PieceEmbedding W}
    (h : IsPreconnected ((𝓡∂ 3).boundary P.Piece))
    (F G : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ModelBoundaryFace P) :
    F = G := by
  obtain ⟨C, x, hx, rfl⟩ := F
  obtain ⟨D, y, hy, rfl⟩ := G
  apply Subtype.ext
  change connectedComponentIn _ x = connectedComponentIn _ y
  rw [h.connectedComponentIn hx, h.connectedComponentIn hy]

end DifferentialGeometry.Topology.ThreeManifold
