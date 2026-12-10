module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.Subtype.Preimage
public import DifferentialGeometry.Topology.Connected.EmbeddingComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageGlobal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u v w

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {X : Type v} {Bs : Type w} [TopologicalSpace Bs] {W : CompactCarrier.{u}}

def EdgeLinkU (ψ : X ≃ W.Carrier) (P : EdgeBundle W) (q : X → Bs) (Hs : X → ℝ) (lvl : ℝ)
    (baseOpen cb : Set Bs) (U edgeSet : Set X) : Prop :=
  ∃ ι : P.Base → Bs, Topology.IsEmbedding ι ∧ range ι = baseOpen ∧ ι '' P.cbase = cb ∧
    (P.source : Set W.Carrier) = ψ '' (U ∩ q ⁻¹' baseOpen) ∧
    (∀ x : P.source, ι (P.proj x) = q (ψ.symm x) ∧ P.height x = Hs (ψ.symm x)) ∧
    P.level = lvl ∧
    (∀ c, P.disk c = ψ '' (U ∩ {p | q p = ι c ∧ Hs p ≤ lvl})) ∧
    (∀ c, P.rim c = ψ '' (U ∩ {p | q p = ι c ∧ Hs p = lvl})) ∧
    P.edgePiece = ψ '' edgeSet

structure StageIdentU {k : ℕ} (ψ : X ≃ W.Carrier) (Q : SmoothSubmersion W k) (q : X → Bs)
    (ι : Q.Base → Bs) (U : Set X) : Prop where
  emb : Topology.IsEmbedding ι
  proj_eq : ∀ x : Q.parent, ι (Q.proj x) = q (ψ.symm x)
  parent_eq : (Q.parent : Set W.Carrier) = ψ '' U

theorem stageSetU {k : ℕ} {ψ : X ≃ W.Carrier} {Q : SmoothSubmersion W k} {q : X → Bs}
    {ι : Q.Base → Bs} {U : Set X} (h : StageIdentU ψ Q q ι U) (S : Set Q.Base) :
    {x | ∃ hx : x ∈ Q.parent, Q.proj ⟨x, hx⟩ ∈ S} = ψ '' (U ∩ q ⁻¹' (ι '' S)) := by
  exact preimage_subtype_eq_image_inter_preimage_of_isEmbedding (psi := ψ) (P := Q.parent)
    (U := U) (proj := Q.proj) (q := q) (iota := ι) h.emb h.parent_eq h.proj_eq S

section Edge

variable {ψ : X ≃ W.Carrier} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A} {Rw : Rows W E} {q : X → Bs} {ι : A.edge.Base → Bs}
  {Hs : X → ℝ} {Vc Cc : Set Bs} {lvl : ℝ} {U : Set X}

theorem edgeSetU_of_stage (hid : StageIdentU ψ A.edge.toSmoothSubmersion q ι U)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs (ψ.symm x)) (hlvl : A.edge.level = lvl)
    (hC : ι '' D.C₂ = Cc) : D.edgeSet = ψ '' (U ∩ (q ⁻¹' Cc ∩ {p | Hs p ≤ lvl})) := by
  ext x
  constructor
  · rintro ⟨hx, hc, hh⟩
    have hxU : x ∈ ψ '' U := hid.parent_eq ▸ hx
    obtain ⟨u, hu, rfl⟩ := hxU
    have hqu : q u = ι (A.edge.proj ⟨ψ u, hx⟩) := by
      rw [hid.proj_eq ⟨ψ u, hx⟩, ψ.symm_apply_apply]
    refine ⟨u, ⟨hu, ?_, ?_⟩, rfl⟩
    · rw [mem_preimage, hqu, ← hC]
      exact ⟨_, hc, rfl⟩
    · change Hs u ≤ lvl
      have h3 := hH ⟨ψ u, hx⟩
      rw [ψ.symm_apply_apply] at h3
      rw [← h3, ← hlvl]
      exact hh
  · rintro ⟨u, ⟨hu, hq, hh⟩, rfl⟩
    rw [← hC] at hq
    obtain ⟨y, hy, hyu⟩ := hq
    have hpar : ψ u ∈ A.edge.parent := by
      rw [← SetLike.mem_coe, hid.parent_eq]
      exact ⟨u, hu, rfl⟩
    refine ⟨hpar, ?_, ?_⟩
    · have h1 := hid.proj_eq ⟨ψ u, hpar⟩
      rw [ψ.symm_apply_apply] at h1
      have h2 : A.edge.proj ⟨ψ u, hpar⟩ = y := hid.emb.injective (h1.trans hyu.symm)
      rw [h2]
      exact hy
    · have h3 := hH ⟨ψ u, hpar⟩
      rw [ψ.symm_apply_apply] at h3
      change A.edge.height ⟨ψ u, hpar⟩ ≤ A.edge.level
      rw [h3, hlvl]
      exact hh

theorem edgeLevelSetU (L : RowsEdgeLink A D Rw)
    (hid : StageIdentU ψ A.edge.toSmoothSubmersion q ι U)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs (ψ.symm x))
    (hV : ι '' (D.edgeBaseOpen : Set A.edge.Base) = Vc) (hlvl : A.edge.level = lvl) :
    ∃ ι' : Rw.edge.Base → Bs, Topology.IsEmbedding ι' ∧ range ι' = Vc ∧
      ι' '' Rw.edge.cbase = ι '' D.C₂ ∧
      (Rw.edge.source : Set W.Carrier) = ψ '' (U ∩ q ⁻¹' Vc) ∧
      (∀ x : Rw.edge.source, ι' (Rw.edge.proj x) = q (ψ.symm x) ∧
        Rw.edge.height x = Hs (ψ.symm x)) ∧ Rw.edge.level = lvl ∧
      ∀ (Pb : Bs → Prop) (φ : ℝ → Prop), (∀ y, Pb y → y ∈ Vc) →
        Subtype.val '' {x : Rw.edge.source | Pb (ι' (Rw.edge.proj x)) ∧
          φ (Rw.edge.height x)} = ψ '' (U ∩ {p | Pb (q p) ∧ φ (Hs p)}) := by
  obtain ⟨hsrc, ⟨e, he, hCb⟩, hht, hlv, -⟩ := L
  have hemb : Topology.IsEmbedding fun c => ι ((e c : D.edgeBaseOpen) : A.edge.Base) :=
    hid.emb.comp (Topology.IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding)
  have hrange : range (fun c => ι ((e c : D.edgeBaseOpen) : A.edge.Base)) = Vc := by
    rw [← hV]
    ext y
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, (e c).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm ⟨z, hz⟩, by simp⟩
  have hsrcX : (Rw.edge.source : Set W.Carrier) = ψ '' (U ∩ q ⁻¹' Vc) := by
    rw [hsrc, ← hV, ← stageSetU hid]
    ext x
    exact A.edge.mem_restrictParent
  have h5 : ∀ x : Rw.edge.source,
      ι ((e (Rw.edge.proj x) : D.edgeBaseOpen) : A.edge.Base) = q (ψ.symm x) ∧
        Rw.edge.height x = Hs (ψ.symm x) := by
    intro x
    obtain ⟨h, hx⟩ := he x
    obtain ⟨h', hh⟩ := hht x
    refine ⟨?_, ?_⟩
    · rw [hx]
      exact hid.proj_eq ⟨x, h⟩
    · rw [hh]
      exact hH ⟨x, h'⟩
  have hcb : (fun c => ι ((e c : D.edgeBaseOpen) : A.edge.Base)) '' Rw.edge.cbase =
      ι '' D.C₂ := by
    rw [← hCb, image_image, image_image]
  refine ⟨_, hemb, hrange, hcb, hsrcX, h5, hlv.trans hlvl, fun Pb φ hPb => ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hP, hφ⟩, rfl⟩
    have hxs : (x : W.Carrier) ∈ ψ '' (U ∩ q ⁻¹' Vc) := hsrcX ▸ x.2
    obtain ⟨u, ⟨hu, -⟩, hux⟩ := hxs
    have hxu : ψ.symm x = u := by rw [← hux, ψ.symm_apply_apply]
    refine ⟨ψ.symm x, ⟨hxu ▸ hu, ?_, ?_⟩, ψ.apply_symm_apply _⟩
    · rw [← (h5 x).1]
      exact hP
    · rw [← (h5 x).2]
      exact hφ
  · rintro ⟨p, ⟨hpU, hP, hφ⟩, rfl⟩
    have hmem : ψ p ∈ (Rw.edge.source : Set W.Carrier) := by
      rw [hsrcX]
      exact ⟨p, ⟨hpU, hPb _ hP⟩, rfl⟩
    have hx5 := h5 ⟨ψ p, hmem⟩
    simp only [Equiv.symm_apply_apply] at hx5
    exact ⟨⟨ψ p, hmem⟩, ⟨by rw [hx5.1]; exact hP, by rw [hx5.2]; exact hφ⟩, rfl⟩

theorem edgeLinkU_of_stage (L : RowsEdgeLink A D Rw)
    (hid : StageIdentU ψ A.edge.toSmoothSubmersion q ι U)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs (ψ.symm x))
    (hV : ι '' (D.edgeBaseOpen : Set A.edge.Base) = Vc) (hlvl : A.edge.level = lvl)
    (hC : ι '' D.C₂ = Cc) (hCV : Cc ⊆ Vc) {edgeSetc : Set X}
    (hE : edgeSetc = U ∩ (q ⁻¹' Cc ∩ {p | Hs p ≤ lvl})) :
    EdgeLinkU ψ Rw.edge q Hs lvl Vc Cc U edgeSetc := by
  obtain ⟨ι', hemb, hrange, hcb, hsrc, h5, hlv, hgen⟩ := edgeLevelSetU L hid hH hV hlvl
  refine ⟨ι', hemb, hrange, hcb.trans hC, hsrc, h5, hlv, fun c => ?_, fun c => ?_, ?_⟩
  · have h := hgen (fun y => y = ι' c) (fun h => h ≤ lvl)
      (fun y hy => hrange ▸ hy ▸ mem_range_self c)
    unfold EdgeBundle.disk
    rw [← h]
    congr 1
    ext x
    simp only [mem_ofPred_eq, hemb.injective.eq_iff, hlv]
  · have h := hgen (fun y => y = ι' c) (fun h => h = lvl)
      (fun y hy => hrange ▸ hy ▸ mem_range_self c)
    unfold EdgeBundle.rim
    rw [← h]
    congr 1
    ext x
    simp only [mem_ofPred_eq, hemb.injective.eq_iff, hlv]
  · have h := hgen (fun y => y ∈ Cc) (fun h => h ≤ lvl) (fun y hy => hrange ▸ hCV hy)
    have hcbC : ι' '' Rw.edge.cbase = Cc := hcb.trans hC
    unfold EdgeBundle.edgePiece
    rw [hE, show U ∩ (q ⁻¹' Cc ∩ {p | Hs p ≤ lvl}) = U ∩ {p | q p ∈ Cc ∧ Hs p ≤ lvl} from rfl,
      ← h]
    congr 1
    ext x
    simp only [mem_ofPred_eq, ← hcbC, hemb.injective.mem_set_image, hlv]

end Edge

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section StageExitsKernel

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe z

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

structure StageIdentData (X : Type v) (Bs : Type w) where
  qs : X → Bs
  q1 : X → Bs
  q0 : X → Bs
  U₂ : Set X
  hS : X → ℝ
  lvl : ℝ
  slimC3 : Set Bs
  slab : Set Bs
  faces : Set Bs
  K₃ : Set Bs
  D₃ : Set Bs
  C₂ : Set Bs
  C₁ : Set Bs
  eO : Set Bs
  cO : Set Bs

abbrev assembleStagesC {W : CompactCarrier.{u}} (Zr : ZeroDomains W)
    (Cu : CuspCores W (Geometrization.GraphPresentation.BoundaryTori.empty W)) (sl : SlimSubmersion W) (ed : EdgeHeightSubmersion W)
    (ci : SmoothSubmersion W 2) : SmoothDecompositionGeometry W (Geometrization.GraphPresentation.BoundaryTori.empty W) where
  zero := Zr
  cusp := Cu
  slim := sl
  edge := ed
  circle := ci

variable {X : Type v} [TopologicalSpace X] {Bs : Type w} [TopologicalSpace Bs]
  {W : CompactCarrier.{u}}

structure StageGeometryKernelU (ψ : X ≃ W.Carrier) (Zr : ZeroDomains W)
    (Cu : CuspCores W (Geometrization.GraphPresentation.BoundaryTori.empty W)) (d : StageIdentData X Bs) where
  slim : SlimSubmersion W
  edge : EdgeHeightSubmersion W
  circle : SmoothSubmersion W 2
  ιslim : slim.Base → Bs
  ιedge : edge.Base → Bs
  ιcircle : circle.Base → Bs
  slim_ident : StageIdent ψ slim.toSmoothSubmersion d.qs ιslim
  edge_ident : StageIdentU ψ edge.toSmoothSubmersion d.q1 ιedge d.U₂
  circle_ident : StageIdent ψ circle d.q0 ιcircle
  slim_C₃ : ιslim '' slim.C₃ = d.slimC3
  slim_slab : ιslim '' slim.slabImage = d.slab
  slim_faces : ιslim '' slim.facePoints = d.faces
  edge_height : ∀ x : edge.parent, edge.height x = d.hS (ψ.symm x)
  edge_level : edge.level = d.lvl
  cut : CutChoice (assembleStagesC Zr Cu slim edge circle)
  cut_K₃ : ιslim '' cut.K₃ = d.K₃
  cut_D₃ : ιslim '' cut.D₃ = d.D₃
  cut_C₂ : ιedge '' cut.C₂ = d.C₂
  cut_C₁ : ιcircle '' cut.C₁ = d.C₁
  cut_edgeOpen : ιedge '' (cut.edgeBaseOpen : Set edge.Base) = d.eO
  cut_circleOpen : ιcircle '' (cut.circleBaseOpen : Set circle.Base) = d.cO
  comp : Component cut.D₃ ≃ Component d.D₃
  comp_eq : ∀ c, ιslim '' c.1 = (comp c).1

abbrev StageGeometryKernelU.A {ψ : X ≃ W.Carrier} {Zr : ZeroDomains W}
    {Cu : CuspCores W (Geometrization.GraphPresentation.BoundaryTori.empty W)} {d : StageIdentData X Bs}
    (P : StageGeometryKernelU ψ Zr Cu d) : SmoothDecompositionGeometry W (Geometrization.GraphPresentation.BoundaryTori.empty W) :=
  assembleStagesC Zr Cu P.slim P.edge P.circle

structure ExitsKernelU {ι : Type z} (ψ : X ≃ W.Carrier) (Zr : ZeroDomains W)
    (Cu : CuspCores W (Geometrization.GraphPresentation.BoundaryTori.empty W)) (d : StageIdentData X Bs)
    (dom inner outer : ι → Set X) (uv : ι → X → ℝ) (Eset : Set X) where
  zero : ZeroLink ψ Zr dom inner outer uv
  stages : StageGeometryKernelU ψ Zr Cu d
  geometry : CutGeometry stages.A stages.cut
  edgeSet_eq : Eset = d.U₂ ∩ (d.q1 ⁻¹' d.C₂ ∩ {p | d.hS p ≤ d.lvl})

theorem ExitsKernelU.rows_tables {ι : Type z} {ψ : X ≃ W.Carrier} {Zr : ZeroDomains W}
    {Cu : CuspCores W (Geometrization.GraphPresentation.BoundaryTori.empty W)} {d : StageIdentData X Bs}
    {dom inner outer : ι → Set X} {uv : ι → X → ℝ} {Eset : Set X}
    (E : ExitsKernelU ψ Zr Cu d dom inner outer uv Eset) (hCV : d.C₂ ⊆ d.eO)
    {M₃ : Set X} (hM3 : M₃ = d.q0 ⁻¹' d.C₁) :
    ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W),
      ZeroLink ψ Rw.zero dom inner outer uv ∧
      SlimLink ψ Rw.slim (fun c : Component d.D₃ => d.qs ⁻¹' c.1)
        (d.qs ⁻¹' d.D₃) ∧
      EdgeLinkU ψ Rw.edge d.q1 d.hS d.lvl d.eO d.C₂ d.U₂ Eset ∧
      CircleLink ψ Rw.circle d.q0 d.cO d.C₁ (d.q0 ⁻¹' d.cO) M₃ := by
  obtain ⟨Rw, L⟩ := rows_of_smooth_stage_geometry74 E.stages.A E.stages.cut E.geometry
  refine ⟨Rw, ?_, ?_, ?_, ?_⟩
  · rw [L.zeroSlim.zero_eq]
    exact E.zero
  · exact slimLink_of_stage L.zeroSlim E.stages.slim_ident E.stages.cut_D₃
      E.stages.comp E.stages.comp_eq
  · exact edgeLinkU_of_stage L.edge E.stages.edge_ident E.stages.edge_height
      E.stages.cut_edgeOpen E.stages.edge_level E.stages.cut_C₂ hCV E.edgeSet_eq
  · exact circleLink_of_stage L.circle E.stages.circle_ident E.stages.cut_circleOpen
      E.stages.cut_C₁ hM3

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end StageExitsKernel

section SubmersionRestriction

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

namespace SmoothSubmersion

variable {k : ℕ}

def restrictStage (Q : SmoothSubmersion W k) (V : TopologicalSpace.Opens Q.Base) :
    SmoothSubmersion W k where
  Base := V
  parent := Q.restrictParent V
  parent_interior := fun _ hx => Q.parent_interior (Q.restrictParent_le V hx)
  proj := Q.restrictProj V
  proj_smooth := Q.restrictProj_smooth V
  proj_submersion := Q.restrictProj_submersion V

@[simp] theorem restrictStage_parent (Q : SmoothSubmersion W k) (V : TopologicalSpace.Opens Q.Base) :
    (Q.restrictStage V).parent = Q.restrictParent V :=
  rfl

end SmoothSubmersion

section Ident

variable {X : Type v} {Bs : Type w} [TopologicalSpace Bs] {k : ℕ}

theorem stageIdent_restrict {ψ : X ≃ W.Carrier} {Q : SmoothSubmersion W k} {q : X → Bs}
    {ι : Q.Base → Bs} {U : Set X} (h : StageIdentU ψ Q q ι U)
    (V : TopologicalSpace.Opens Q.Base) (hU : ∀ p, q p ∈ ι '' (V : Set Q.Base) → p ∈ U) :
    StageIdent ψ (Q.restrictStage V) q (fun b : V => ι b) where
  emb := h.emb.comp Topology.IsEmbedding.subtypeVal
  proj_eq := fun x => h.proj_eq (Q.restrictIncl V x)
  parent_pre := fun p hp => by
    obtain ⟨b, hb⟩ := hp
    let b' : V := b
    have hb' : ι b'.1 = q p := hb
    have hpU : p ∈ U := hU p ⟨b'.1, b'.2, hb'⟩
    have hpar : ψ p ∈ (Q.parent : Set W.Carrier) := by
      rw [h.parent_eq]
      exact mem_image_of_mem _ hpU
    refine Q.mem_restrictParent_of hpar ?_
    have h1 := h.proj_eq ⟨ψ p, hpar⟩
    rw [ψ.symm_apply_apply] at h1
    have h2 : Q.proj ⟨ψ p, hpar⟩ = b'.1 := h.emb.injective (h1.trans hb'.symm)
    rw [h2]
    exact b'.2

end Ident

section Components

variable {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]

def actualComponentEquiv (ι : Y → Z) (hι : Topology.IsEmbedding ι) (S : Set Y) :
    Component S ≃ Component (ι '' S) where
  toFun c := ⟨ι '' c.1, by
    obtain ⟨x, hx, hc⟩ := c.2
    exact ⟨ι x, mem_image_of_mem ι hx, by rw [hc]; exact DifferentialGeometry.Connected.Topology.IsEmbedding.image_connectedComponentIn hι hx⟩⟩
  invFun c := ⟨ι ⁻¹' c.1, by
    obtain ⟨z, ⟨x, hx, rfl⟩, hc⟩ := c.2
    refine ⟨x, hx, ?_⟩
    rw [hc, ← DifferentialGeometry.Connected.Topology.IsEmbedding.image_connectedComponentIn hι hx, preimage_image_eq _ hι.injective]⟩
  left_inv c := Subtype.ext (preimage_image_eq _ hι.injective)
  right_inv c := by
    apply Subtype.ext
    change ι '' (ι ⁻¹' c.1) = c.1
    obtain ⟨z, ⟨x, hx, rfl⟩, hc⟩ := c.2
    refine image_preimage_eq_of_subset ?_
    rw [hc]
    exact (connectedComponentIn_subset _ _).trans (image_subset_range _ _)

@[simp] theorem actualComponentEquiv_apply (ι : Y → Z) (hι : Topology.IsEmbedding ι)
    (S : Set Y) (c : Component S) : (actualComponentEquiv ι hι S c).1 = ι '' c.1 :=
  rfl

def actualComponentEquivOfEq {S S' : Set Y} (h : S = S') :
    Component S ≃ Component S' :=
  h ▸ Equiv.refl _

@[simp] theorem actualComponentEquivOfEq_val {S S' : Set Y} (h : S = S')
    (c : Component S) : (actualComponentEquivOfEq h c).1 = c.1 := by
  subst h
  rfl

end Components

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end SubmersionRestriction
