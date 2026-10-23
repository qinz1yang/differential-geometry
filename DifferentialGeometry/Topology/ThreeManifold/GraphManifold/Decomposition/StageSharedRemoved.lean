import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeRows
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageJunctions74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothStageGeometry74 W E}
  {D : StageCutChoice74 A}

theorem shared_removed_JN74 [IsEmpty (Fin n)] (R : StageCutRows74 A D)
    (hKR : ∀ i, pieceBoundary (A.zero.piece i) ∩ D.slimSet ⊆
      relInt (regionM1 A.zero A.cusp) D.slimSet) :
    ∀ σ : ActualSharedFace R.slimPieces,
      R.slimPieces.endSet σ.1 ⊆ relInt (regionM1 A.zero A.cusp) D.slimSet := by
  intro σ x hx0
  obtain ⟨F', hF'⟩ := Option.isSome_iff_exists.1 σ.2
  have hset := R.slim.shared_eq σ.1 F' hF'
  have hsl : x ∈ D.slimSet := by
    rw [← R.slim.union_eq]
    exact mem_iUnion.2 ⟨σ.1.1.1, R.slimPieces.endSet_subset_GSAFE σ.1 hx0⟩
  rw [hset] at hx0
  rcases F' with ⟨i, Fm⟩ | ⟨b, -⟩
  · obtain ⟨p, hp, rfl⟩ := hx0
    refine hKR i ⟨⟨p, ?_, rfl⟩, hsl⟩
    obtain ⟨y, -, hm⟩ := Fm.2
    rw [hm] at hp
    exact connectedComponentIn_subset _ _ hp
  · exact (IsEmpty.false b).elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
