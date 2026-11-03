module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Layers

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.VertexLayer

theorem faceEquiv_exhausted {W : _root_.DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u}}
    {V : _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.VertexLayer W} {m : ℕ}
    (e : Fin m ≃ Σ v : Fin V.vertexCount, _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ModelBoundaryFace (V.vertex v).piece)
    (k : Fin V.vertexCount) :
    (⋃ (f : Fin m) (_ : (e f).1 = k),
      (V.vertex (e f).1).piece.map '' (e f).2.1) = (V.vertex k).boundaryImage := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun f hf => ?_
    have key : ∀ p : Σ v : Fin V.vertexCount, _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ModelBoundaryFace (V.vertex v).piece, p.1 = k →
        (V.vertex p.1).piece.map '' p.2.1 ⊆ (V.vertex k).boundaryImage := by
      rintro ⟨v, F⟩ hv
      dsimp only at hv
      subst hv
      exact image_mono F.subset
    exact key (e f) hf
  · rintro _ ⟨q, hq, rfl⟩
    refine mem_iUnion₂.2 ⟨e.symm ⟨k, _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Component.of hq⟩, by rw [Equiv.apply_symm_apply], ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨q, mem_connectedComponentIn hq, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.VertexLayer
