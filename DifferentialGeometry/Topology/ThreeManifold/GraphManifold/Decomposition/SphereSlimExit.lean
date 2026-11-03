module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereSlim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def sphereSlimArcExit : SphereArcExit sphereZeroDomains sphereCuspCores where
  F := slimMap
  smooth := contMDiff_slimMap
  injective := slimMap_injective
  fullRank p := (mfderiv_slimMap_bijective p).1
  ends :=
    { kind := fun b => bif b then none else some slimSharedNeighbour
      fn := fun _ x => sphereHeight x + 3 / 5
      near := fun _ => slimNear
      shared_eq := by
        intro b F hk
        cases b
        · have hF : slimSharedNeighbour = F := Option.some_injective _ hk
          subst hF
          rw [range_slimMap_end]
          change _ = pieceBoundary sphereInnerBall
          rw [pieceBoundary_innerBall]
          ext x
          simp only [slimEndHeight, Bool.cond_false, mem_ofPred_eq]
          constructor <;> intro hx <;> linarith
        · exact absurd hk.symm (Option.some_ne_none F)
      near_interior := fun _ _ _ hx => BoundarylessManifold.isInteriorPoint
      fn_smooth := fun _ _ => (contMDiff_sphereHeight.add contMDiff_const).contMDiffOn
      fn_regular := fun _ _ x _ h0 => slimEndFn_mfderiv x h0
      fn_level := by
        intro b hk
        cases b
        · exact absurd hk (Option.some_ne_none _)
        · rw [range_slimMap_end]
          ext x
          simp only [slimEndHeight, Bool.cond_true, mem_ofPred_eq]
          constructor
          · intro hx
            refine ⟨?_, by linarith⟩
            change -15 / 17 < sphereHeight x
            linarith
          · rintro ⟨-, hx⟩
            linarith
      fn_eq := by
        intro b hk
        rw [range_slimMap]
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩
          exact ⟨h3, by linarith⟩
        · rintro ⟨h3, h2⟩
          have h3' : -15 / 17 < sphereHeight x := h3
          exact ⟨⟨h3'.le, by linarith⟩, h3⟩ }

def sphereSlimExits : Fin 1 → SlimPieceExit sphereZeroDomains sphereCuspCores :=
  fun _ => .sphereArc sphereSlimArcExit

def sphereSlimPiecesOfExits : SlimPieces sphereW sphereZeroDomains sphereCuspCores :=
  slimPiecesOfExits sphereSlimExits fun j j' h => absurd (Subsingleton.elim j j') h

theorem sphereSlimPiecesOfExits_count : sphereSlimPiecesOfExits.count = 1 :=
  rfl

theorem sphereSlimPiecesOfExits_piece (j : Fin 1) :
    sphereSlimPiecesOfExits.piece j = sphereSlimPiece :=
  rfl

theorem sphereSlimPiecesOfExits_endKind (b : Bool) :
    sphereSlimPiecesOfExits.endKind ⟨((0 : Fin 1), b), trivial⟩ =
      sphereSlimPieces.endKind ⟨((0 : Fin 1), b), trivial⟩ := by
  cases b <;> rfl

theorem sphereSlimPiecesOfExits_shared (e : sphereSlimPiecesOfExits.End)
    (F : NeighbourFace sphereZeroDomains sphereCuspCores)
    (hk : sphereSlimPiecesOfExits.endKind e = some F) :
    sphereSlimPiecesOfExits.endSet e = neighbourSet F :=
  slimPiecesOfExits_shared_eq sphereSlimExits _ e F hk

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
