import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FC39StageGeometryH74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPieceExit74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
  {C : CuspCores W E}

def slimPiecesOfExits74 {m : ℕ} (X : Fin m → SlimPieceExit74 Z C)
    (hdisj : Pairwise fun j j' => Disjoint (range (X j).piece.map) (range (X j').piece.map)) :
    SlimPiecesV2 W Z C where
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

theorem slimPiecesOfExits74_shared_eq {m : ℕ} (X : Fin m → SlimPieceExit74 Z C)
    (hdisj : Pairwise fun j j' => Disjoint (range (X j).piece.map) (range (X j').piece.map))
    (e : (slimPiecesOfExits74 X hdisj).End) (F : NeighbourFace Z C)
    (hk : (slimPiecesOfExits74 X hdisj).endKind e = some F) :
    (slimPiecesOfExits74 X hdisj).endSet e = neighbourSet F :=
  ((X e.1.1).image_end_eq e.1.2 e.2).trans ((X e.1.1).slice_eq_of_kind_some e.1.2 e.2 F hk)

structure SlimExit74 (A : SmoothStageGeometry74 W E) (D : StageCutChoice74 A) where
  count : ℕ
  exit : Fin count → SlimPieceExit74 A.zero A.cusp
  componentEquiv : Fin count ≃ ActualComponent D.D₃
  piece_range : ∀ j, range (exit j).piece.map =
    {x | ∃ h : x ∈ A.slim.parent, A.slim.proj ⟨x, h⟩ ∈ (componentEquiv j).1}

theorem SlimExit74.disjoint {A : SmoothStageGeometry74 W E} {D : StageCutChoice74 A}
    (X : SlimExit74 A D) :
    Pairwise fun j j' => Disjoint (range (X.exit j).piece.map) (range (X.exit j').piece.map) := by
  intro j j' hne
  rw [X.piece_range j, X.piece_range j']
  refine Set.disjoint_left.2 ?_
  rintro x ⟨h, hx⟩ ⟨h', hx'⟩
  have hc := ActualComponent.disjoint_of_ne (fun h0 => hne (X.componentEquiv.injective h0))
  exact Set.disjoint_left.1 hc hx hx'

def slimCutPieces_of_exit74 {A : SmoothStageGeometry74 W E} {D : StageCutChoice74 A}
    (X : SlimExit74 A D) : SlimCutPieces74 A D where
  pieces := slimPiecesOfExits74 X.exit X.disjoint
  componentEquiv := X.componentEquiv
  piece_range := X.piece_range
  shared_eq := slimPiecesOfExits74_shared_eq X.exit X.disjoint

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
