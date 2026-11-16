module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.Topology.ThreeManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBundle

theorem wholeComponent_subset_edgePiece {W : CompactCarrier.{u}} (P : EdgeBundle W)
    (C : P.EdgeBaseComponent) : P.wholeComponent C ⊆ P.edgePiece := by
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact ⟨x, ⟨Component.subset _ hx, hx'⟩, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBundle
