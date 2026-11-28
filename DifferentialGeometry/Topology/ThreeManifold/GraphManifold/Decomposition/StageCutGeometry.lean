module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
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

local instance diskChartsStage : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

structure EdgeCutFacts (A : SmoothDecompositionGeometry W E) (D : CutChoice A) where
  rank_two : ∀ x : D.edgeSource, D.edgeHeight x = A.edge.level →
    Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
      (mfderiv W.model (𝓡 1) (A.edge.restrictProj D.edgeBaseOpen) x v,
        mfderiv W.model 𝓘(ℝ, ℝ) D.edgeHeight x v)
  proper : ∀ K : Set D.edgeBaseOpen, IsCompact K →
    IsCompact (Subtype.val '' {x : D.edgeSource | A.edge.restrictProj D.edgeBaseOpen x ∈ K ∧
      D.edgeHeight x ≤ A.edge.level})
  fibre_disk : ∀ c : D.edgeBaseOpen, ∃ φ : ClosedCell 2 → W.Carrier,
    IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ ∧
      range φ = Subtype.val '' {x : D.edgeSource | A.edge.restrictProj D.edgeBaseOpen x = c ∧
        D.edgeHeight x ≤ A.edge.level}
  cbase_compact : IsCompact (Subtype.val ⁻¹' D.C₂ : Set D.edgeBaseOpen)
  cbase_domain : ∀ c ∈ frontier (Subtype.val ⁻¹' D.C₂ : Set D.edgeBaseOpen),
    ∃ U : TopologicalSpace.Opens D.edgeBaseOpen, c ∈ U ∧
      ∃ φ : D.edgeBaseOpen → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
        (Subtype.val ⁻¹' D.C₂ : Set D.edgeBaseOpen) ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'}

def edgeBundleOfCut (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (F : EdgeCutFacts A D) : EdgeBundle W where
  Base := D.edgeBaseOpen
  source := D.edgeSource
  source_interior := fun _ hx => A.edge.parent_interior (A.edge.restrictParent_le _ hx)
  proj := A.edge.restrictProj D.edgeBaseOpen
  proj_smooth := A.edge.restrictProj_smooth _
  proj_submersion := A.edge.restrictProj_submersion _
  height := D.edgeHeight
  height_smooth := D.edgeHeight_smooth
  level := A.edge.level
  rank_two := F.rank_two
  proper := F.proper
  fibre_disk := F.fibre_disk
  cbase := Subtype.val ⁻¹' D.C₂
  cbase_compact := F.cbase_compact
  cbase_domain := F.cbase_domain

structure CircleCutFacts (A : SmoothDecompositionGeometry W E) (D : CutChoice A) where
  neighborhood : D.circleBaseOpen → TopologicalSpace.Opens D.circleBaseOpen
  mem_neighborhood : ∀ c, c ∈ neighborhood c
  trivialization : (c : D.circleBaseOpen) →
    (TopologicalSpace.Opens.comap (A.circle.restrictProj D.circleBaseOpen) (neighborhood c))
      ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ ((neighborhood c) × Circle)
  projection_trivialization : ∀ c x, ((trivialization c x).1).val =
    A.circle.restrictProj D.circleBaseOpen x.val
  proper : ∀ K : Set D.circleBaseOpen, IsCompact K →
    IsCompact (Subtype.val '' (A.circle.restrictProj D.circleBaseOpen ⁻¹' K))
  cbase_compact : IsCompact (Subtype.val ⁻¹' D.C₁ : Set D.circleBaseOpen)
  saturation : D.M₃ = D.circleRegion

def circleBundleOfCut (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (F : CircleCutFacts A D) : CircleBundle W where
  Base := D.circleBaseOpen
  domain := D.circleSource
  domain_interior := fun _ hx => A.circle.parent_interior (A.circle.restrictParent_le _ hx)
  proj := A.circle.restrictProj D.circleBaseOpen
  proj_smooth := A.circle.restrictProj_smooth _
  proj_submersion := A.circle.restrictProj_submersion _
  neighborhood := F.neighborhood
  mem_neighborhood := F.mem_neighborhood
  trivialization := F.trivialization
  projection_trivialization := F.projection_trivialization
  cbase := Subtype.val ⁻¹' D.C₁
  cbase_compact := F.cbase_compact

namespace CutChoice

variable {A : SmoothDecompositionGeometry W E} (D : CutChoice A)

theorem edgePiece_edgeBundleOfCut (F : EdgeCutFacts A D) :
    (edgeBundleOfCut A D F).edgePiece = D.edgeSet := by
  ext x
  constructor
  · rintro ⟨y, ⟨hc, hh⟩, rfl⟩
    exact ⟨A.edge.restrictParent_le _ y.2, hc, hh⟩
  · rintro ⟨h, hc, hh⟩
    exact ⟨⟨x, A.edge.mem_restrictParent_of h (D.C₂_sub hc)⟩, ⟨hc, hh⟩, rfl⟩

theorem region_circleBundleOfCut (F : CircleCutFacts A D) :
    (circleBundleOfCut A D F).region = D.circleRegion := by
  ext x
  constructor
  · rintro ⟨y, hc, rfl⟩
    exact ⟨A.circle.restrictParent_le _ y.2, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨x, A.circle.mem_restrictParent_of h (D.C₁_sub hc)⟩, hc, rfl⟩

theorem region_circleBundleOfCut_eq_M₃ (F : CircleCutFacts A D) :
    (circleBundleOfCut A D F).region = D.M₃ :=
  (D.region_circleBundleOfCut F).trans F.saturation.symm

end CutChoice

structure SlimCutPieces (A : SmoothDecompositionGeometry W E) (D : CutChoice A) where
  pieces : SlimPieces W A.zero A.cusp
  componentEquiv : Fin pieces.count ≃ Component D.D₃
  piece_range : ∀ j, range (pieces.piece j).map =
    {x | ∃ h : x ∈ A.slim.parent, A.slim.proj ⟨x, h⟩ ∈ (componentEquiv j).1}
  shared_eq : ∀ e F, pieces.endKind e = some F → pieces.endSet e = neighbourSet F

structure CutRows (A : SmoothDecompositionGeometry W E) (D : CutChoice A) where
  slim : SlimCutPieces A D
  edgeFacts : EdgeCutFacts A D
  circleFacts : CircleCutFacts A D
  edgeModels : EdgeComponentModels (edgeBundleOfCut A D edgeFacts)

namespace CutRows

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (R : Decomposition.CutRows A D)

abbrev slimPieces : SlimPieces W A.zero A.cusp :=
  R.slim.pieces

abbrev edge : EdgeBundle W :=
  edgeBundleOfCut A D R.edgeFacts

abbrev circle : CircleBundle W :=
  circleBundleOfCut A D R.circleFacts

end CutRows

structure CutCoverFacts (A : SmoothDecompositionGeometry W E) (D : CutChoice A) where
  cover : ((⋃ i, range (A.zero.piece i).map) ∪ ⋃ b, range (A.cusp.piece b).map) ∪ D.slimSet ∪
    D.M₂ = univ
  slimSet_subset_M₁ : D.slimSet ⊆ zeroCuspComplement A.zero A.cusp
  edgeSet_subset_M₂ : D.edgeSet ⊆ D.M₂
  zero_cusp_disjoint : ∀ i b, Disjoint (range (A.zero.piece i).map) (range (A.cusp.piece b).map)

structure JunctionFaceFacts (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (R : CutRows A D) where
  horizontal : R.edge.EdgeEnd → R.slimPieces.ResidualFace
  horizontal_disk : ∀ e, R.edge.disk e.1 ⊆ R.slimPieces.residualSet (horizontal e)
  edge_faces : ∀ F, D.edgeSet ∩ R.slimPieces.residualSet F =
    ⋃ (e : R.edge.EdgeEnd) (_ : horizontal e = F), R.edge.disk e.1
  frontier_M₂_eq_residualBoundary : frontier D.M₂ = R.slimPieces.residualBoundary
  region_boundary : D.M₃ ∩ R.slimPieces.residualBoundary =
    R.slimPieces.residualBoundary \ Topology.relInterior R.slimPieces.residualBoundary R.edge.horizontalDisks
  slimSet_inter_M₂_eq_iUnion_endSet : D.slimSet ∩ D.M₂ = ⋃ e : R.slimPieces.NewEnd, R.slimPieces.endSet e.1
  shared_removed : ∀ σ : SharedFace R.slimPieces,
    R.slimPieces.endSet σ.1 ⊆ Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet

structure JunctionRimFacts (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (R : CutRows A D) where
  rimBase : R.edge.Base → R.circle.Base
  rimBase_smooth : ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase R.edge.cbase
  rim_fibre : ∀ c ∈ R.edge.cbase, R.edge.rim c = R.circle.fibre (rimBase c)
  edge_region : D.edgeSet ∩ D.M₃ = R.edge.vertical
  local_faces : ∀ c ∈ frontier R.circle.cbase, ∃ U : TopologicalSpace.Opens R.circle.Base,
    c ∈ U ∧
    ∃ (L : Finset (CircleFaceLabel R.slimPieces.ResidualFace R.edge.EdgeBaseComponent))
      (φ : CircleFaceLabel R.slimPieces.ResidualFace R.edge.EdgeBaseComponent →
        R.circle.Base → ℝ),
      1 ≤ L.card ∧ L.card ≤ 2 ∧
      (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
        {c' | c' ∈ U ∧ c' ∈ R.circle.cbase ∧ φ f c' = 0} =
          {c' | c' ∈ U ∧ c' ∈ R.circle.cbase ∧
            R.circle.fibre c' ⊆ circleFaceSet R.slimPieces R.edge f}) ∧
      (Surjective fun w : TangentSpace (𝓡 2) c =>
        fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
      R.circle.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0}

open scoped Classical in
def CutRows.cornerT {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    (R : CutRows A D) (x : R.circle.domain) : ℝ :=
  if hx : (x : W.Carrier) ∈ R.edge.source then R.edge.height ⟨x, hx⟩ - R.edge.level else 0

structure CornerDescent {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {R : CutRows A D} (F : JunctionFaceFacts A D R) (G : JunctionRimFacts A D R)
    (e : R.edge.EdgeEnd) where
  patch : TopologicalSpace.Opens R.circle.Base
  rim_mem : G.rimBase e.1 ∈ patch
  Tb : R.circle.Base → ℝ
  hb : R.circle.Base → ℝ
  Tb_smooth : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ Tb patch
  hb_smooth : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ hb patch
  desc : ∀ x : R.circle.domain, R.circle.proj x ∈ patch →
    R.cornerT x = Tb (R.circle.proj x) ∧
      R.slimPieces.residualFn (F.horizontal e) x = hb (R.circle.proj x)
  center : Tb (G.rimBase e.1) = 0 ∧ hb (G.rimBase e.1) = 0

structure CornerRank {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {R : CutRows A D} (F : JunctionFaceFacts A D R) (G : JunctionRimFacts A D R)
    (e : R.edge.EdgeEnd) where
  point : R.circle.domain
  point_proj : R.circle.proj point = G.rimBase e.1
  rank : Surjective (mfderiv W.model 𝓘(ℝ, ℝ × ℝ)
    (fun z : R.circle.domain => (R.cornerT z, R.slimPieces.residualFn (F.horizontal e) z)) point)
  nbhd : Set R.circle.domain
  nbhd_open : IsOpen nbhd
  fibre_sub : R.circle.proj ⁻¹' {G.rimBase e.1} ⊆ nbhd
  nbhd_buffer : ∀ x ∈ nbhd, (x : W.Carrier) ∈ R.edge.source ∧
    (x : W.Carrier) ∈ R.slimPieces.residualNear (F.horizontal e)
  sign : ∀ x ∈ nbhd,
    ((x : W.Carrier) ∈ R.slimPieces.rowSet (R.slimPieces.residualOwner (F.horizontal e)) ↔
      R.slimPieces.residualFn (F.horizontal e) x ≤ 0) ∧
    ((x : W.Carrier) ∈ R.edge.wholeComponent e.component ↔
      0 ≤ R.slimPieces.residualFn (F.horizontal e) x ∧ R.cornerT x ≤ 0) ∧
    ((x : W.Carrier) ∈ R.circle.region ↔
      0 ≤ R.cornerT x ∧ 0 ≤ R.slimPieces.residualFn (F.horizontal e) x)

structure CornerDescended {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {R : CutRows A D} {F : JunctionFaceFacts A D R} {G : JunctionRimFacts A D R}
    {e : R.edge.EdgeEnd} (K : CornerRank F G e) where
  descended : R.edge.Base → ℝ
  descended_smooth : ∃ U : TopologicalSpace.Opens R.edge.Base, e.1 ∈ U ∧
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ descended U
  descended_regular : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) descended e.1 ≠ 0
  descended_eq : ∀ x ∈ K.nbhd, ∃ hx : (x : W.Carrier) ∈ R.edge.source,
    R.slimPieces.residualFn (F.horizontal e) x = descended (R.edge.proj ⟨x, hx⟩)

structure CornerCutFacts {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {R : CutRows A D} (F : JunctionFaceFacts A D R) (G : JunctionRimFacts A D R) where
  descent : ∀ e, CornerDescent F G e
  rank : ∀ e, CornerRank F G e
  descended : ∀ e, CornerDescended (rank e)

structure CutGeometry (A : SmoothDecompositionGeometry W E) (D : CutChoice A) where
  rows : CutRows A D
  cover : CutCoverFacts A D
  faces : JunctionFaceFacts A D rows
  rims : JunctionRimFacts A D rows
  corners : CornerCutFacts faces rims

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section StageHorizontalDisks

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
  {A : SmoothDecompositionGeometry W E} (D : CutChoice A)
  {X Bs : Type*} (ψ : X ≃ W.Carrier) (q1 q0 : X → Bs) (ιe : A.edge.Base → Bs)
  (ιc : A.circle.Base → Bs) (H : X → ℝ)

theorem edgeBundle_disk_eq (F : EdgeCutFacts A D)
    (hproj : ∀ x : A.edge.parent, ιe (A.edge.proj x) = q1 (ψ.symm x))
    (hinj : Function.Injective ιe)
    (hpar : ∀ y, q1 y ∈ ιe '' (D.edgeBaseOpen : Set A.edge.Base) → H y ≤ A.edge.level →
      (ψ y) ∈ A.edge.parent)
    (hH : ∀ x : A.edge.parent, A.edge.height x = H (ψ.symm x)) (c : D.edgeBaseOpen) :
    (edgeBundleOfCut A D F).disk c = ψ '' {y | q1 y = ιe c.1 ∧ H y ≤ A.edge.level} := by
  ext z
  constructor
  · rintro ⟨x, ⟨hp, hh⟩, rfl⟩
    have hxp : (x : W.Carrier) ∈ A.edge.parent := A.edge.restrictParent_le _ x.2
    have h1 : A.edge.proj ⟨x, hxp⟩ = c.1 := congrArg Subtype.val hp
    exact ⟨ψ.symm x, ⟨(hproj ⟨x, hxp⟩).symm.trans (congrArg ιe h1),
      Eq.mp (congrArg (fun t : ℝ => t ≤ A.edge.level) (hH ⟨x, hxp⟩)) hh⟩,
      ψ.apply_symm_apply x⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    have hpy : ψ y ∈ A.edge.parent :=
      hpar y (h1 ▸ ⟨c.1, c.2, rfl⟩) h2
    have hproj' : A.edge.proj ⟨ψ y, hpy⟩ = c.1 :=
      hinj ((hproj ⟨ψ y, hpy⟩).trans ((congrArg q1 (ψ.symm_apply_apply y)).trans h1))
    have hsrc : ψ y ∈ D.edgeSource :=
      A.edge.mem_restrictParent_of hpy (by rw [hproj']; exact c.2)
    refine ⟨⟨ψ y, hsrc⟩, ⟨Subtype.ext hproj', ?_⟩, rfl⟩
    exact Eq.mp (congrArg (fun t : ℝ => t ≤ A.edge.level)
      ((hH ⟨ψ y, hpy⟩).trans (congrArg H (ψ.symm_apply_apply y))).symm) h2

theorem edgeBundle_horizontalDisks_eq (F : EdgeCutFacts A D)
    (hproj : ∀ x : A.edge.parent, ιe (A.edge.proj x) = q1 (ψ.symm x))
    (hinj : Function.Injective ιe)
    (hpar : ∀ y, q1 y ∈ ιe '' (D.edgeBaseOpen : Set A.edge.Base) → H y ≤ A.edge.level →
      (ψ y) ∈ A.edge.parent)
    (hH : ∀ x : A.edge.parent, A.edge.height x = H (ψ.symm x)) :
    (edgeBundleOfCut A D F).horizontalDisks = ψ '' {y | (∃ c : D.edgeBaseOpen,
      c ∈ frontier (edgeBundleOfCut A D F).cbase ∧ q1 y = ιe c.1) ∧ H y ≤ A.edge.level} := by
  ext z
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, hz⟩
    obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := (Set.ext_iff.1
      (edgeBundle_disk_eq D ψ q1 ιe H F hproj hinj hpar hH e.1) z).1 hz
    exact ⟨y, ⟨⟨e.1, e.2, h1⟩, h2⟩, rfl⟩
  · rintro ⟨y, ⟨⟨c, hc, h1⟩, h2⟩, rfl⟩
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, (Set.ext_iff.1
      (edgeBundle_disk_eq D ψ q1 ιe H F hproj hinj hpar hH c) _).2
        ⟨y, ⟨h1, h2⟩, rfl⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end StageHorizontalDisks

section StageRimBase

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
  {A : SmoothDecompositionGeometry W E} (D : CutChoice A)
  {X Bs : Type*} (ψ : X ≃ W.Carrier) (q1 q0 : X → Bs) (ιe : A.edge.Base → Bs)
  (ιc : A.circle.Base → Bs) (H : X → ℝ)

theorem edgeBundle_rim_eq (F : EdgeCutFacts A D)
    (hproj : ∀ x : A.edge.parent, ιe (A.edge.proj x) = q1 (ψ.symm x))
    (hinj : Function.Injective ιe)
    (hpar : ∀ y, q1 y ∈ ιe '' (D.edgeBaseOpen : Set A.edge.Base) → H y ≤ A.edge.level →
      (ψ y) ∈ A.edge.parent)
    (hH : ∀ x : A.edge.parent, A.edge.height x = H (ψ.symm x)) (c : D.edgeBaseOpen) :
    (edgeBundleOfCut A D F).rim c = ψ '' {y | q1 y = ιe c.1 ∧ H y = A.edge.level} := by
  ext z
  constructor
  · rintro ⟨x, ⟨hp, hh⟩, rfl⟩
    have hxp : (x : W.Carrier) ∈ A.edge.parent := A.edge.restrictParent_le _ x.2
    have h1 : A.edge.proj ⟨x, hxp⟩ = c.1 := congrArg Subtype.val hp
    have h2 : A.edge.height ⟨x, hxp⟩ = A.edge.level := hh
    refine ⟨ψ.symm x, ⟨?_, ?_⟩, ψ.apply_symm_apply x⟩
    · rw [← hproj ⟨x, hxp⟩, h1]
    · rw [← hH ⟨x, hxp⟩]
      exact h2
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    have hpy : ψ y ∈ A.edge.parent :=
      hpar y (h1 ▸ ⟨c.1, c.2, rfl⟩) (le_of_eq h2)
    have hproj' : A.edge.proj ⟨ψ y, hpy⟩ = c.1 := by
      apply hinj
      rw [hproj ⟨ψ y, hpy⟩, ψ.symm_apply_apply, h1]
    have hsrc : ψ y ∈ D.edgeSource :=
      A.edge.mem_restrictParent_of hpy (by rw [hproj']; exact c.2)
    refine ⟨⟨ψ y, hsrc⟩, ⟨Subtype.ext hproj', ?_⟩, rfl⟩
    change A.edge.height ⟨ψ y, hpy⟩ = A.edge.level
    rw [hH ⟨ψ y, hpy⟩, ψ.symm_apply_apply]
    exact h2

theorem circleBundle_fibre_eq (G : CircleCutFacts A D)
    (hproj : ∀ x : A.circle.parent, ιc (A.circle.proj x) = q0 (ψ.symm x))
    (hinj : Function.Injective ιc)
    (hpar : ∀ y, q0 y ∈ range ιc → ψ y ∈ A.circle.parent) (b : D.circleBaseOpen) :
    (circleBundleOfCut A D G).fibre b = ψ '' (q0 ⁻¹' {ιc b.1}) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxp : (x : W.Carrier) ∈ A.circle.parent := A.circle.restrictParent_le _ x.2
    have h1 : A.circle.proj ⟨x, hxp⟩ = b.1 := congrArg Subtype.val hx
    refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
    rw [mem_preimage, mem_singleton_iff, ← hproj ⟨x, hxp⟩, h1]
  · rintro ⟨y, hy, rfl⟩
    have hy' : q0 y = ιc b.1 := hy
    have hpy : ψ y ∈ A.circle.parent := hpar y (hy' ▸ ⟨b.1, rfl⟩)
    have hproj' : A.circle.proj ⟨ψ y, hpy⟩ = b.1 := by
      apply hinj
      rw [hproj ⟨ψ y, hpy⟩, ψ.symm_apply_apply, hy']
    have hsrc : ψ y ∈ D.circleSource :=
      A.circle.mem_restrictParent_of hpy (by rw [hproj']; exact b.2)
    exact ⟨⟨ψ y, hsrc⟩, Subtype.ext hproj', rfl⟩

theorem exists_rimBase (F : EdgeCutFacts A D) (G : CircleCutFacts A D)
    (hprojE : ∀ x : A.edge.parent, ιe (A.edge.proj x) = q1 (ψ.symm x))
    (hinjE : Function.Injective ιe)
    (hparE : ∀ y, q1 y ∈ ιe '' (D.edgeBaseOpen : Set A.edge.Base) → H y ≤ A.edge.level →
      (ψ y) ∈ A.edge.parent)
    (hH : ∀ x : A.edge.parent, A.edge.height x = H (ψ.symm x))
    (hprojC : ∀ x : A.circle.parent, ιc (A.circle.proj x) = q0 (ψ.symm x))
    (hinjC : Function.Injective ιc)
    (hparC : ∀ y, q0 y ∈ range ιc → ψ y ∈ A.circle.parent)
    (hrim : ∀ c : D.edgeBaseOpen, c.1 ∈ D.C₂ → ∃ b : D.circleBaseOpen,
      {y | q1 y = ιe c.1 ∧ H y = A.edge.level} = q0 ⁻¹' {ιc b.1}) :
    ∃ rimBase : (edgeBundleOfCut A D F).Base → (circleBundleOfCut A D G).Base,
      ∀ c ∈ (edgeBundleOfCut A D F).cbase,
        (edgeBundleOfCut A D F).rim c = (circleBundleOfCut A D G).fibre (rimBase c) := by
  classical
  by_cases hC : D.C₂ = ∅
  · have hbot := D.edgeBaseOpen_empty hC
    have hE : IsEmpty D.edgeBaseOpen := by
      refine ⟨fun c => ?_⟩
      obtain ⟨z, hz⟩ := c
      rw [hbot] at hz
      exact hz
    have : IsEmpty (edgeBundleOfCut A D F).Base := hE
    exact ⟨fun c => isEmptyElim c, fun c => isEmptyElim c⟩
  · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 hC
    obtain ⟨b₀, -⟩ := hrim ⟨w, D.C₂_sub hw⟩ hw
    refine ⟨fun c => if h : c.1 ∈ D.C₂ then Classical.choose (hrim c h) else b₀, fun c hc => ?_⟩
    have hc' : c.1 ∈ D.C₂ := hc
    have hdef : (if h : c.1 ∈ D.C₂ then Classical.choose (hrim c h) else b₀) =
        Classical.choose (hrim c hc') := by
      simp only [hc', ↓reduceDIte]
    have h1 := edgeBundle_rim_eq D ψ q1 ιe H F hprojE hinjE hparE hH c
    have h2 := circleBundle_fibre_eq D ψ q0 ιc G hprojC hinjC hparC
      (Classical.choose (hrim c hc'))
    have h3 : {y | q1 y = ιe c.1 ∧ H y = A.edge.level} =
        q0 ⁻¹' {ιc (Classical.choose (hrim c hc')).1} := Classical.choose_spec (hrim c hc')
    refine h1.trans ?_
    rw [h3]
    refine h2.symm.trans ?_
    exact congrArg (circleBundleOfCut A D G).fibre hdef.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end StageRimBase

section RowsDecompositionLink

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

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
  zeroCuspComplement_eq : zeroCuspComplement Rw.zero Rw.cusp = zeroCuspComplement A.zero A.cusp
  slimExcisedRegion_eq : slimExcisedRegion Rw.slim = D.M₂
  edgeExcisedRegion_eq : edgeExcisedRegion Rw.slim Rw.edge = D.M₃
  circle_region_eq_edgeExcisedRegion : Rw.circle.region = D.M₃

structure RowsDecompositionLink (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (Rw : Rows W E) : Prop where
  zeroSlim : RowsZeroSlimLink A D Rw
  edge : RowsEdgeLink A D Rw
  circle : RowsCircleLink A D Rw
  regions : RowsRegionLink A D Rw

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end RowsDecompositionLink
