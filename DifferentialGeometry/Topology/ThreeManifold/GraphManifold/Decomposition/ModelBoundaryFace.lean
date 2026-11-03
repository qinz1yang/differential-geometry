module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isEmpty_modelBoundaryFace_of_boundary_eq_empty {W : CompactCarrier.{u}}
    (P : PieceEmbedding W) (h : (𝓡∂ 3).boundary P.Piece = ∅) :
    IsEmpty (ModelBoundaryFace P) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨x, hx, -⟩ := F.2
  rw [h] at hx
  exact hx.elim

end DifferentialGeometry.Topology.ThreeManifold
