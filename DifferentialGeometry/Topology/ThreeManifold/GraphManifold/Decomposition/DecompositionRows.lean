module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import DifferentialGeometry.Topology.Ehresmann.CornerTubeChart
public import DifferentialGeometry.Topology.RelativeInterior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerPatch
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopConfiguration
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseComponents
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem circle_components :
    ∃ l : ℕ, 0 < l ∧ ∃ c : Fin l → Circle → Circle,
      ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j) := by
  have hfront : ∀ x : Circle, x ∉ frontier (univ : Set Circle) := by
    intro x hx
    rw [frontier_univ] at hx
    exact hx
  obtain ⟨m, l, e, a, c, ε, -, -, hc, -, -⟩ := finite_interval_circle_components
    (Base := Circle) (C := univ) isCompact_univ (fun x hx => absurd hx (hfront x))
  have hprod : IsEmpty (Fin m × Bool) := ⟨fun p => hfront (ε p).1 (ε p).2⟩
  have hl : 0 < l := by
    rcases e.symm (Component.of (mem_univ (1 : Circle))) with j | j
    · exact (hprod.false (j, true)).elim
    · exact j.pos
  exact ⟨l, hl, c, hc⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end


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
    { zeroCuspComplement_eq := rfl
      slimExcisedRegion_eq := H.rows.slimExcisedRegion_eq
      edgeExcisedRegion_eq := H.rows.edgeExcisedRegion_eq
      circle_region_eq_edgeExcisedRegion := region_eq_M₃ H }

theorem rows_of_smooth_stage_geometry74 (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (H : CutGeometry A D) : ∃ Rw : Rows W E, RowsDecompositionLink A D Rw :=
  ⟨rowsOfDecompositionGeometry A D H, rowsOfDecompositionGeometry_link A D H⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
end

section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

def slimLoopProjection (x : slimWc.Carrier) : Circle :=
  slimProjection (slimLoopDiffeomorph x)

theorem slimLoopProjection_smooth : ContMDiff slimWc.model (𝓡 1) ∞ slimLoopProjection :=
  slimProjection_smooth.comp slimLoopDiffeomorph.contMDiff

theorem slimLoopProjection_submersion (x : slimWc.Carrier) :
    Surjective (mfderiv slimWc.model (𝓡 1) slimLoopProjection x) := by
  have h := slimLoopProjectionOnUniv_submersion (⟨x, trivial⟩ : (⊤ : TopologicalSpace.Opens slimWc.Carrier))
  have h2 := DifferentialGeometry.mfderiv_restrict_open (I := slimWc.model) (J := 𝓡 1)
    slimLoopProjection (⊤ : TopologicalSpace.Opens slimWc.Carrier) ⟨x, trivial⟩
  exact h2 ▸ h

def slimLoopFibre : ClosureSphere.{0} → slimWc.Carrier :=
  slimLoopDiffeomorph.symm ∘ slimSphereMap

theorem slimLoopFibre_embedding : IsSmoothEmbedding (𝓡 2) slimWc.model ∞ slimLoopFibre := by
  have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ slimLoopFibre :=
    slimLoopDiffeomorph.symm.contMDiff.comp slimSphereMap_smooth
  have hemb : Topology.IsEmbedding slimLoopFibre :=
    slimLoopDiffeomorph.symm.toHomeomorph.isEmbedding.comp slimSphereMap_embedding.isEmbedding
  have hinj : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 3) slimLoopFibre z) := by
    intro z
    have h1 := mfderiv_comp (I := 𝓡 2) (I' := 𝓡∂ 3) (I'' := 𝓡 3) z
      (g := slimLoopDiffeomorph.symm) (f := slimSphereMap)
      (slimLoopDiffeomorph.symm.contMDiff.mdifferentiableAt (by simp))
      (slimSphereMap_smooth.mdifferentiableAt (by simp))
    change Injective (mfderiv (𝓡 2) (𝓡 3) (slimLoopDiffeomorph.symm ∘ slimSphereMap) z)
    rw [h1]
    exact (slimLoopDiffeomorph.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (slimSphereMap_derivative z)
  exact Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior (by simp) hs hemb hinj fun _ =>
    BoundarylessManifold.isInteriorPoint

theorem slimLoopFibre_range :
    range slimLoopFibre = {x | x ∈ (univ : Set slimWc.Carrier) ∧ slimLoopProjection x = 1} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hz : slimSphereMap z ∈ range slimSphereMap := mem_range_self z
    rw [slimSphereMap_range] at hz
    refine ⟨mem_univ _, ?_⟩
    change slimProjection (slimLoopDiffeomorph (slimLoopDiffeomorph.symm (slimSphereMap z))) = 1
    rw [slimLoopDiffeomorph.apply_symm_apply]
    exact hz
  · rintro ⟨-, hx⟩
    have hy : slimLoopDiffeomorph x ∈ range slimSphereMap := by
      rw [slimSphereMap_range]
      exact hx
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, by
      change slimLoopDiffeomorph.symm (slimSphereMap z) = x
      rw [hz]
      exact slimLoopDiffeomorph.symm_apply_apply x⟩

def slimLoopExit : SphereLoopExit slimWc where
  region :=
    { O := univ
      isClopen := isClopen_univ
      interior := fun x _ => ((NoCuts.interiorDiffeomorph sphereTwoTimesCircleLift).symm x).property
      connected := isPreconnected_univ }
  p := slimLoopProjection
  fibre := slimLoopFibre
  p_smooth := slimLoopProjection_smooth.contMDiffOn
  p_sub := fun x _ => slimLoopProjection_submersion x
  fibre_embedding := slimLoopFibre_embedding
  fibre_range := slimLoopFibre_range

def slimLoopSlimExit : SlimExit slimLoopDecompositionGeometry slimLoopCutChoice where
  count := 1
  exit := fun _ => .sphereLoop slimLoopExit
  componentEquiv := slimLoopSlimCut.componentEquiv
  piece_range := fun j =>
    (range_sphereLoopPiece slimLoopExit).trans
      ((slimLoopSlimCut.piece_range j).symm.trans
        (wholePiece_range sphereTwoTimesCircleLift)).symm

def slimLoopSlimCutOfExit : SlimCutPieces slimLoopDecompositionGeometry slimLoopCutChoice :=
  slimCutPiecesOfExit slimLoopSlimExit

theorem slimLoopSlimCutOfExit_union : slimLoopSlimCutOfExit.pieces.union = univ :=
  slimLoopSlimCutOfExit.union_eq.trans slimLoopCutChoice_slimSet

instance slimLoopNeighbourFace_isEmpty : IsEmpty (NeighbourFace slimZero slimCusps) :=
  ⟨fun F => by
    rcases F with F | F
    · exact F.1.elim0
    · exact F.1.elim0⟩

instance slimLoopOfExit_end_isEmpty : IsEmpty slimLoopSlimCutOfExit.pieces.End :=
  ⟨fun e => e.2.elim⟩

instance slimLoopOfExit_residual_isEmpty : IsEmpty slimLoopSlimCutOfExit.pieces.ResidualFace :=
  ⟨fun F => by
    rcases F with F | e
    · exact (slimLoopNeighbourFace_isEmpty.false F.1)
    · exact (slimLoopOfExit_end_isEmpty.false e.1)⟩

instance slimLoopOfExit_shared_isEmpty :
    IsEmpty (SharedFace slimLoopSlimCutOfExit.pieces) :=
  ⟨fun e => slimLoopOfExit_end_isEmpty.false e.1⟩

def slimLoopCutGeometryOfExit :
    CutGeometry slimLoopDecompositionGeometry slimLoopCutChoice :=
  CutGeometry.ofSlim slimZero slimCusps slimLoopSubmersion slimLoopCutChoice
    slimLoopSlimCutOfExit slimLoopCutChoice_excisedRegion_eq_empty
    (eq_univ_of_univ_subset fun x _ => Or.inl (Or.inr (slimLoopCutChoice_slimSet ▸ mem_univ x)))
    (fun x _ => slim_zeroCuspComplement_eq_univ ▸ mem_univ x)
    (fun i _ => i.elim0) slimLoopOfExit_residual_isEmpty slimLoopOfExit_shared_isEmpty

def slimLoopRowsOfExit : Rows slimWc (BoundaryTori.empty slimWc) :=
  rowsOfDecompositionGeometry slimLoopDecompositionGeometry slimLoopCutChoice slimLoopCutGeometryOfExit

theorem slimLoopRowsOfExit_slim :
    slimLoopRowsOfExit.slim.count = 1 ∧ slimLoopRowsOfExit.slim.union = univ :=
  ⟨rfl, slimLoopSlimCutOfExit_union⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
end

end
