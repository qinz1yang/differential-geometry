import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageGeometryA74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

structure ZeroSlimLink74 (A : SmoothStageGeometry74 W E) (D : StageCutChoice74 A)
    (Rw : FC39RowsV2 W E) : Prop where
  zero_eq : Rw.zero = A.zero
  cusp_eq : Rw.cusp = A.cusp
  slim_union : Rw.slim.union = D.slimSet
  slim_components : ∃ e : Fin Rw.slim.count ≃ ActualComponent D.D₃, ∀ j,
    range (Rw.slim.piece j).map =
      {x | ∃ h : x ∈ A.slim.parent, A.slim.proj ⟨x, h⟩ ∈ (e j).1}

structure EdgeLink74 (A : SmoothStageGeometry74 W E) (D : StageCutChoice74 A)
    (Rw : FC39RowsV2 W E) : Prop where
  edge_source : (Rw.edge.source : Set W.Carrier) = D.edgeSource
  edge_base : ∃ e : Rw.edge.Base ≃ₘ⟮𝓡 1, 𝓡 1⟯ D.edgeBaseOpen,
    (∀ x : Rw.edge.source, ∃ h : (x : W.Carrier) ∈ A.edge.parent,
      ((e (Rw.edge.proj x) : D.edgeBaseOpen) : A.edge.Base) = A.edge.proj ⟨x, h⟩) ∧
    Subtype.val '' (e '' Rw.edge.cbase) = D.C₂
  edge_height : ∀ x : Rw.edge.source, ∃ h : (x : W.Carrier) ∈ A.edge.parent,
    Rw.edge.height x = A.edge.height ⟨x, h⟩
  edge_level : Rw.edge.level = A.edge.level
  edge_piece : Rw.edge.edgePiece = D.edgeSet

structure CircleLink74 (A : SmoothStageGeometry74 W E) (D : StageCutChoice74 A)
    (Rw : FC39RowsV2 W E) : Prop where
  circle_domain : (Rw.circle.domain : Set W.Carrier) = D.circleSource
  circle_base : ∃ e : Rw.circle.Base ≃ₘ⟮𝓡 2, 𝓡 2⟯ D.circleBaseOpen,
    (∀ x : Rw.circle.domain, ∃ h : (x : W.Carrier) ∈ A.circle.parent,
      ((e (Rw.circle.proj x) : D.circleBaseOpen) : A.circle.Base) = A.circle.proj ⟨x, h⟩) ∧
    Subtype.val '' (e '' Rw.circle.cbase) = D.C₁
  circle_region : Rw.circle.region = D.circleRegion

structure RegionsLink74 (A : SmoothStageGeometry74 W E) (D : StageCutChoice74 A)
    (Rw : FC39RowsV2 W E) : Prop where
  regionM1_eq : regionM1 Rw.zero Rw.cusp = regionM1 A.zero A.cusp
  regionM2_eq : regionM2 Rw.slim = D.M₂
  regionM3_eq : regionM3 Rw.slim Rw.edge = D.M₃
  region_M3 : Rw.circle.region = D.M₃

structure StageRowsLink74 (A : SmoothStageGeometry74 W E) (D : StageCutChoice74 A)
    (Rw : FC39RowsV2 W E) : Prop where
  zeroSlim : ZeroSlimLink74 A D Rw
  edge : EdgeLink74 A D Rw
  circle : CircleLink74 A D Rw
  regions : RegionsLink74 A D Rw

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
