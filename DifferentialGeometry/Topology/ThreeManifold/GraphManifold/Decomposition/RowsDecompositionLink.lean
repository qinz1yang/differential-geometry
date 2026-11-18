module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

structure RowsZeroSlimLink (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (Rw : Rows W E) : Prop where
  zero_eq : Rw.zero = A.zero
  cusp_eq : Rw.cusp = A.cusp
  slim_union : Rw.slim.union = D.slimSet
  slim_components : ∃ e : Fin Rw.slim.count ≃ Component D.D₃, ∀ j,
    range (Rw.slim.piece j).map =
      {x | ∃ h : x ∈ A.slim.parent, A.slim.proj ⟨x, h⟩ ∈ (e j).1}

structure RowsEdgeLink (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (Rw : Rows W E) : Prop where
  edge_source : (Rw.edge.source : Set W.Carrier) = D.edgeSource
  edge_base : ∃ e : Rw.edge.Base ≃ₘ⟮𝓡 1, 𝓡 1⟯ D.edgeBaseOpen,
    (∀ x : Rw.edge.source, ∃ h : (x : W.Carrier) ∈ A.edge.parent,
      ((e (Rw.edge.proj x) : D.edgeBaseOpen) : A.edge.Base) = A.edge.proj ⟨x, h⟩) ∧
    Subtype.val '' (e '' Rw.edge.cbase) = D.C₂
  edge_height : ∀ x : Rw.edge.source, ∃ h : (x : W.Carrier) ∈ A.edge.parent,
    Rw.edge.height x = A.edge.height ⟨x, h⟩
  edge_level : Rw.edge.level = A.edge.level
  edge_piece : Rw.edge.edgePiece = D.edgeSet

structure RowsCircleLink (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (Rw : Rows W E) : Prop where
  circle_domain : (Rw.circle.domain : Set W.Carrier) = D.circleSource
  circle_base : ∃ e : Rw.circle.Base ≃ₘ⟮𝓡 2, 𝓡 2⟯ D.circleBaseOpen,
    (∀ x : Rw.circle.domain, ∃ h : (x : W.Carrier) ∈ A.circle.parent,
      ((e (Rw.circle.proj x) : D.circleBaseOpen) : A.circle.Base) = A.circle.proj ⟨x, h⟩) ∧
    Subtype.val '' (e '' Rw.circle.cbase) = D.C₁
  circle_region : Rw.circle.region = D.circleRegion

structure RowsRegionLink (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (Rw : Rows W E) : Prop where
  regionM1_eq : zeroCuspComplement Rw.zero Rw.cusp = zeroCuspComplement A.zero A.cusp
  regionM2_eq : slimExcisedRegion Rw.slim = D.M₂
  regionM3_eq : edgeExcisedRegion Rw.slim Rw.edge = D.M₃
  circle_region_eq_edgeExcisedRegion : Rw.circle.region = D.M₃

structure RowsDecompositionLink (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (Rw : Rows W E) : Prop where
  zeroSlim : RowsZeroSlimLink A D Rw
  edge : RowsEdgeLink A D Rw
  circle : RowsCircleLink A D Rw
  regions : RowsRegionLink A D Rw

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
