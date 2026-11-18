module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsDecompositionLink
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CornerTubes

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

def rowsOfDecompositionGeometry (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (H : CutGeometry A D) : Rows W E where
  zero := A.zero
  cusp := A.cusp
  slim := H.rows.slimPieces
  edge := H.rows.edge
  edgeModels := H.rows.edgeModels
  circle := H.rows.circle
  junctions := junctions_of_decomposition74 A D H
  labelledTubes := labelledCornerTubes_of_decomposition74 A D H

def edgeBaseDiffeomorph (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (F : EdgeCutFacts A D) : (edgeBundleOfCut A D F).Base ≃ₘ⟮𝓡 1, 𝓡 1⟯ D.edgeBaseOpen :=
  Diffeomorph.refl (𝓡 1) D.edgeBaseOpen ∞

def circleBaseDiffeomorph (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (F : CircleCutFacts A D) : (circleBundleOfCut A D F).Base ≃ₘ⟮𝓡 2, 𝓡 2⟯ D.circleBaseOpen :=
  Diffeomorph.refl (𝓡 2) D.circleBaseOpen ∞

theorem edgeBase_cbase (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (F : EdgeCutFacts A D) :
    Subtype.val '' (edgeBaseDiffeomorph A D F '' (edgeBundleOfCut A D F).cbase) = D.C₂ := by
  ext c
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact hz
  · intro hc
    exact ⟨⟨c, D.C₂_sub hc⟩, ⟨⟨c, D.C₂_sub hc⟩, hc, rfl⟩, rfl⟩

theorem circleBase_cbase (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (F : CircleCutFacts A D) :
    Subtype.val '' (circleBaseDiffeomorph A D F '' (circleBundleOfCut A D F).cbase) = D.C₁ := by
  ext c
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact hz
  · intro hc
    exact ⟨⟨c, D.C₁_sub hc⟩, ⟨⟨c, D.C₁_sub hc⟩, hc, rfl⟩, rfl⟩

theorem rowsOfDecompositionGeometry_link (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (H : CutGeometry A D) : RowsDecompositionLink A D (rowsOfDecompositionGeometry A D H) where
  zeroSlim :=
    { zero_eq := rfl
      cusp_eq := rfl
      slim_union := H.rows.slim.union_eq
      slim_components := ⟨H.rows.slim.componentEquiv, H.rows.slim.piece_range⟩ }
  edge :=
    { edge_source := rfl
      edge_base := ⟨edgeBaseDiffeomorph A D H.rows.edgeFacts,
        fun x => ⟨A.edge.restrictParent_le _ x.2, rfl⟩,
        edgeBase_cbase A D H.rows.edgeFacts⟩
      edge_height := fun x => ⟨A.edge.restrictParent_le _ x.2, rfl⟩
      edge_level := rfl
      edge_piece := H.rows.edgePiece_eq }
  circle :=
    { circle_domain := rfl
      circle_base := ⟨circleBaseDiffeomorph A D H.rows.circleFacts,
        fun x => ⟨A.circle.restrictParent_le _ x.2, rfl⟩,
        circleBase_cbase A D H.rows.circleFacts⟩
      circle_region := D.region_circleBundleOfCut H.rows.circleFacts }
  regions :=
    { regionM1_eq := rfl
      regionM2_eq := H.rows.slimExcisedRegion_eq
      regionM3_eq := H.rows.edgeExcisedRegion_eq
      circle_region_eq_edgeExcisedRegion := region_eq_M₃ H }

theorem rows_of_smooth_stage_geometry74 (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (H : CutGeometry A D) : ∃ Rw : Rows W E, RowsDecompositionLink A D Rw :=
  ⟨rowsOfDecompositionGeometry A D H, rowsOfDecompositionGeometry_link A D H⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
