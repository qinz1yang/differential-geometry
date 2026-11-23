module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimCircle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
  {C : CuspCores W E}

def slimPiecesOfExits {m : ℕ} (X : Fin m → SlimPieceExit Z C)
    (hdisj : Pairwise fun j j' => Disjoint (range (X j).piece.map) (range (X j').piece.map)) :
    SlimPieces W Z C where
  count := m
  piece j := (X j).piece
  model j := (X j).model
  disjoint := hdisj
  endFace e := (X e.1.1).endFace e.1.2 e.2
  endFace_eq e := (X e.1.1).endFace_val e.1.2 e.2
  endFace_exhausted j Fc := (X j).endFace_exhausted Fc
  endKind e := (X e.1.1).endKind e.1.2 e.2
  endFn e := (X e.1.1.1).endFn e.1.1.2 e.1.2
  endNear e := (X e.1.1.1).endNear e.1.1.2 e.1.2
  endNear_interior e := (X e.1.1.1).endNear_interior e.1.1.2 e.1.2 e.2
  endFn_smooth e := (X e.1.1.1).endFn_smooth e.1.1.2 e.1.2 e.2
  endFn_regular e := (X e.1.1.1).endFn_regular e.1.1.2 e.1.2 e.2
  endFn_level e := ((X e.1.1.1).image_end_eq e.1.1.2 e.1.2).trans
    ((X e.1.1.1).endFn_level e.1.1.2 e.1.2 e.2)
  endFn_eq e := (X e.1.1.1).endFn_eq e.1.1.2 e.1.2 e.2

theorem slimPiecesOfExits_shared_eq {m : ℕ} (X : Fin m → SlimPieceExit Z C)
    (hdisj : Pairwise fun j j' => Disjoint (range (X j).piece.map) (range (X j').piece.map))
    (e : (slimPiecesOfExits X hdisj).End) (F : NeighbourFace Z C)
    (hk : (slimPiecesOfExits X hdisj).endKind e = some F) :
    (slimPiecesOfExits X hdisj).endSet e = neighbourSet F :=
  ((X e.1.1).image_end_eq e.1.2 e.2).trans ((X e.1.1).slice_eq_of_kind_some e.1.2 e.2 F hk)

structure SlimExit (A : SmoothDecompositionGeometry W E) (D : CutChoice A) where
  count : ℕ
  exit : Fin count → SlimPieceExit A.zero A.cusp
  componentEquiv : Fin count ≃ Component D.D₃
  piece_range : ∀ j, range (exit j).piece.map =
    {x | ∃ h : x ∈ A.slim.parent, A.slim.proj ⟨x, h⟩ ∈ (componentEquiv j).1}

theorem SlimExit.disjoint {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    (X : SlimExit A D) :
    Pairwise fun j j' => Disjoint (range (X.exit j).piece.map) (range (X.exit j').piece.map) := by
  intro j j' hne
  rw [X.piece_range j, X.piece_range j']
  refine Set.disjoint_left.2 ?_
  rintro x ⟨h, hx⟩ ⟨h', hx'⟩
  have hc := Component.disjoint_of_ne (fun h0 => hne (X.componentEquiv.injective h0))
  exact Set.disjoint_left.1 hc hx hx'

def slimCutPiecesOfExit {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    (X : SlimExit A D) : SlimCutPieces A D where
  pieces := slimPiecesOfExits X.exit X.disjoint
  componentEquiv := X.componentEquiv
  piece_range := X.piece_range
  shared_eq := slimPiecesOfExits_shared_eq X.exit X.disjoint

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
