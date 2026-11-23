module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerPatch
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A}

theorem shared_removed [IsEmpty (Fin n)] (R : CutRows A D)
    (hKR : ∀ i, pieceBoundary (A.zero.piece i) ∩ D.slimSet ⊆
      Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet) :
    ∀ σ : SharedFace R.slimPieces,
      R.slimPieces.endSet σ.1 ⊆ Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet := by
  intro σ x hx0
  obtain ⟨F', hF'⟩ := Option.isSome_iff_exists.1 σ.2
  have hset := R.slim.shared_eq σ.1 F' hF'
  have hsl : x ∈ D.slimSet := by
    rw [← R.slim.union_eq]
    exact mem_iUnion.2 ⟨σ.1.1.1, R.slimPieces.endSet_subset σ.1 hx0⟩
  rw [hset] at hx0
  rcases F' with ⟨i, Fm⟩ | ⟨b, -⟩
  · obtain ⟨p, hp, rfl⟩ := hx0
    refine hKR i ⟨⟨p, ?_, rfl⟩, hsl⟩
    obtain ⟨y, -, hm⟩ := Fm.2
    rw [hm] at hp
    exact connectedComponentIn_subset _ _ hp
  · exact (IsEmpty.false b).elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
