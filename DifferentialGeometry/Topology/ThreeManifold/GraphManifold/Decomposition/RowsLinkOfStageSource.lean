module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.Subtype.Preimage
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {Bs : Type v} [TopologicalSpace Bs]

structure StageIdentSrc {k : ℕ} (Q : SmoothSubmersion W k) (q : W.Carrier → Bs)
    (ι : Q.Base → Bs) (src : Set W.Carrier) : Prop where
  emb : Topology.IsEmbedding ι
  proj_eq : ∀ x : Q.parent, ι (Q.proj x) = q x
  parent_eq : (Q.parent : Set W.Carrier) = src

theorem stageSetSrc {k : ℕ} {Q : SmoothSubmersion W k} {q : W.Carrier → Bs} {ι : Q.Base → Bs}
    {src : Set W.Carrier} (h : StageIdentSrc Q q ι src) (S : Set Q.Base) :
    {x | ∃ hx : x ∈ Q.parent, Q.proj ⟨x, hx⟩ ∈ S} = src ∩ q ⁻¹' (ι '' S) := by
  simpa using preimage_subtype_eq_image_inter_preimage_of_isEmbedding
    (psi := Equiv.refl W.Carrier) (P := Q.parent) (U := src) (proj := Q.proj) (q := q)
    (iota := ι) h.emb (by simpa using h.parent_eq) (by simpa using h.proj_eq) S

section Slim

variable {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
  {Rw : Rows W E} {q : W.Carrier → Bs} {ι : A.slim.Base → Bs} {src : Set W.Carrier}

theorem slimLinkSrc_of_stage (L : RowsZeroSlimLink A D Rw)
    (hid : StageIdentSrc A.slim.toSmoothSubmersion q ι src) {D₃c : Set Bs}
    (hD : ι '' D.D₃ = D₃c) (comp : Component D.D₃ ≃ Component D₃c)
    (hcomp : ∀ c, ι '' c.1 = (comp c).1) :
    Rw.slim.union = src ∩ q ⁻¹' D₃c ∧
      ∃ σ : Fin Rw.slim.count ≃ Component D₃c, ∀ j,
        range (Rw.slim.piece j).map = src ∩ q ⁻¹' (σ j).1 := by
  obtain ⟨-, -, hun, e, he⟩ := L
  refine ⟨?_, e.trans comp, fun j => ?_⟩
  · rw [hun, ← hD, ← stageSetSrc hid]
    rfl
  · change range (Rw.slim.piece j).map = src ∩ q ⁻¹' (comp (e j)).1
    rw [he j, ← hcomp, ← stageSetSrc hid]

end Slim

section Edge

variable {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
  {Rw : Rows W E} {q : W.Carrier → Bs} {ι : A.edge.Base → Bs} {Hs : W.Carrier → ℝ}
  {lvl : ℝ} {edgeParent : Set W.Carrier}

theorem edgeLinkSrc_of_stage (L : RowsEdgeLink A D Rw)
    (hid : StageIdentSrc A.edge.toSmoothSubmersion q ι edgeParent)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs x) (hlvl : A.edge.level = lvl)
    {base1 : Set Bs} (hrange : range ι ⊆ base1) {src1 : Set W.Carrier}
    (hsrc1 : src1 = edgeParent ∩ {p | Hs p ≤ lvl}) {edgePieceB : Set W.Carrier}
    (hC : ι '' D.C₂ = q '' edgePieceB)
    (hE : edgePieceB = edgeParent ∩ q ⁻¹' (ι '' D.C₂) ∩ {p | Hs p ≤ lvl}) :
    ∃ ι' : Rw.edge.Base → Bs, Topology.IsEmbedding ι' ∧ range ι' ⊆ base1 ∧
      ι' '' Rw.edge.cbase = q '' edgePieceB ∧
      (∀ x : Rw.edge.source, (x : W.Carrier) ∈ edgeParent ∧ ι' (Rw.edge.proj x) = q x ∧
        Rw.edge.height x = Hs x) ∧ Rw.edge.level = lvl ∧
      (∀ c', Rw.edge.disk c' = src1 ∩ q ⁻¹' {ι' c'}) ∧ Rw.edge.edgePiece = edgePieceB := by
  obtain ⟨hsrc, ⟨e, he, hCb⟩, hht, hlv, hpc⟩ := L
  have hemb : Topology.IsEmbedding fun c => ι ((e c : D.edgeBaseOpen) : A.edge.Base) :=
    hid.emb.comp (Topology.IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding)
  have hcb : (fun c => ι ((e c : D.edgeBaseOpen) : A.edge.Base)) '' Rw.edge.cbase =
      q '' edgePieceB := by
    rw [← hC, ← hCb, image_image, image_image]
  have h5 : ∀ x : Rw.edge.source, (x : W.Carrier) ∈ edgeParent ∧
      ι ((e (Rw.edge.proj x) : D.edgeBaseOpen) : A.edge.Base) = q x ∧
        Rw.edge.height x = Hs x := by
    intro x
    obtain ⟨h, hx⟩ := he x
    obtain ⟨h', hh⟩ := hht x
    refine ⟨?_, ?_, ?_⟩
    · rw [← hid.parent_eq]
      exact h
    · rw [hx]
      exact hid.proj_eq ⟨x, h⟩
    · rw [hh]
      exact hH ⟨x, h'⟩
  refine ⟨_, hemb, ?_, hcb, h5, hlv.trans hlvl, fun c' => ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact hrange ⟨_, rfl⟩
  · ext y
    constructor
    · rintro ⟨x, ⟨hP, hφ⟩, rfl⟩
      obtain ⟨hpar, hproj, hheight⟩ := h5 x
      refine ⟨?_, ?_⟩
      · rw [hsrc1]
        exact ⟨hpar, by rw [mem_ofPred_eq, ← hheight, ← hlv.trans hlvl]; exact hφ⟩
      · change q x = _
        rw [← hproj, hP]
    · rintro ⟨hy1, hy2⟩
      rw [hsrc1] at hy1
      obtain ⟨hyp, hyh⟩ := hy1
      have hy2' : q y = ι ((e c' : D.edgeBaseOpen) : A.edge.Base) := hy2
      have hpar : y ∈ A.edge.parent := by
        rw [← SetLike.mem_coe, hid.parent_eq]
        exact hyp
      have h2 : A.edge.proj ⟨y, hpar⟩ = ((e c' : D.edgeBaseOpen) : A.edge.Base) :=
        hid.emb.injective ((hid.proj_eq ⟨y, hpar⟩).trans hy2')
      have hmem : y ∈ (Rw.edge.source : Set W.Carrier) := by
        rw [hsrc]
        exact (A.edge.mem_restrictParent).2 ⟨hpar, by rw [h2]; exact (e c').2⟩
      have h3 : e (Rw.edge.proj ⟨y, hmem⟩) = e c' := Subtype.ext (by
        obtain ⟨h0, hx0⟩ := he ⟨y, hmem⟩
        rw [hx0]
        exact h2)
      refine ⟨⟨y, hmem⟩, ⟨e.injective h3, ?_⟩, rfl⟩
      obtain ⟨h', hh⟩ := hht ⟨y, hmem⟩
      rw [(h5 ⟨y, hmem⟩).2.2, hlv, hlvl]
      exact hyh
  · rw [hpc, hE]
    ext x
    constructor
    · rintro ⟨hx, hc, hh⟩
      have hxp : x ∈ edgeParent := by
        rw [← hid.parent_eq]
        exact hx
      refine ⟨⟨hxp, ?_⟩, ?_⟩
      · rw [mem_preimage, ← hid.proj_eq ⟨x, hx⟩]
        exact ⟨_, hc, rfl⟩
      · rw [mem_ofPred_eq, ← hH ⟨x, hx⟩, ← hlvl]
        exact hh
    · rintro ⟨⟨hxp, hq⟩, hh⟩
      have hpar : x ∈ A.edge.parent := by
        rw [← SetLike.mem_coe, hid.parent_eq]
        exact hxp
      obtain ⟨y, hy, hyx⟩ := hq
      have h2 : A.edge.proj ⟨x, hpar⟩ = y :=
        hid.emb.injective ((hid.proj_eq ⟨x, hpar⟩).trans hyx.symm)
      refine ⟨hpar, by rw [h2]; exact hy, ?_⟩
      rw [hH ⟨x, hpar⟩, hlvl]
      exact hh

end Edge

section Circle

variable {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
  {Rw : Rows W E} {q : W.Carrier → Bs} {ι : A.circle.Base → Bs} {src0 : Set W.Carrier}

theorem circleLinkSrc_of_stage (L : RowsCircleLink A D Rw)
    (hid : StageIdentSrc A.circle q ι src0) {base0 : Set Bs} (hrange : range ι ⊆ base0)
    {remB : Set W.Carrier} (hC : ι '' D.C₁ = q '' remB)
    (hR : remB = src0 ∩ q ⁻¹' (ι '' D.C₁)) :
    ∃ ι' : Rw.circle.Base → Bs, Topology.IsEmbedding ι' ∧ range ι' ⊆ base0 ∧
      ι' '' Rw.circle.cbase = q '' remB ∧
      (∀ x : Rw.circle.domain, (x : W.Carrier) ∈ src0 ∧ ι' (Rw.circle.proj x) = q x) ∧
      (∀ c', Rw.circle.fibre c' = src0 ∩ q ⁻¹' {ι' c'}) ∧ Rw.circle.region = remB := by
  obtain ⟨hdom, ⟨e, he, hCb⟩, hregion⟩ := L
  have hemb : Topology.IsEmbedding fun c => ι ((e c : D.circleBaseOpen) : A.circle.Base) :=
    hid.emb.comp (Topology.IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding)
  have hcb : (fun c => ι ((e c : D.circleBaseOpen) : A.circle.Base)) '' Rw.circle.cbase =
      q '' remB := by
    rw [← hC, ← hCb, image_image, image_image]
  have h4 : ∀ x : Rw.circle.domain, (x : W.Carrier) ∈ src0 ∧
      ι ((e (Rw.circle.proj x) : D.circleBaseOpen) : A.circle.Base) = q x := by
    intro x
    obtain ⟨h, hx⟩ := he x
    refine ⟨?_, ?_⟩
    · rw [← hid.parent_eq]
      exact h
    · rw [hx]
      exact hid.proj_eq ⟨x, h⟩
  refine ⟨_, hemb, ?_, hcb, h4, fun c' => ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact hrange ⟨_, rfl⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : Rw.circle.proj x = c' := hx
      obtain ⟨hs, hq⟩ := h4 x
      exact ⟨hs, by rw [mem_preimage, ← hq, hx']; rfl⟩
    · rintro ⟨hy1, hy2⟩
      have hy2' : q y = ι ((e c' : D.circleBaseOpen) : A.circle.Base) := hy2
      have hpar : y ∈ A.circle.parent := by
        rw [← SetLike.mem_coe, hid.parent_eq]
        exact hy1
      have h2 : A.circle.proj ⟨y, hpar⟩ = ((e c' : D.circleBaseOpen) : A.circle.Base) :=
        hid.emb.injective ((hid.proj_eq ⟨y, hpar⟩).trans hy2')
      have hmem : y ∈ (Rw.circle.domain : Set W.Carrier) := by
        rw [hdom]
        exact (A.circle.mem_restrictParent).2 ⟨hpar, by rw [h2]; exact (e c').2⟩
      refine ⟨⟨y, hmem⟩, ?_, rfl⟩
      have h3 : e (Rw.circle.proj ⟨y, hmem⟩) = e c' := Subtype.ext (by
        obtain ⟨h0, hx0⟩ := he ⟨y, hmem⟩
        rw [hx0]
        exact h2)
      exact e.injective h3
  · rw [hregion, hR, ← stageSetSrc hid]
    rfl

end Circle

section CutSets

variable {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E} {D : CutChoice A}

theorem edgeSetSrc_of_stage {q : W.Carrier → Bs} {ι : A.edge.Base → Bs}
    {Hs : W.Carrier → ℝ} {lvl : ℝ} {edgeParent : Set W.Carrier}
    (hid : StageIdentSrc A.edge.toSmoothSubmersion q ι edgeParent)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs x) (hlvl : A.edge.level = lvl) :
    D.edgeSet = edgeParent ∩ q ⁻¹' (ι '' D.C₂) ∩ {p | Hs p ≤ lvl} := by
  ext x
  constructor
  · rintro ⟨hx, hc, hh⟩
    have hxp : x ∈ edgeParent := by
      rw [← hid.parent_eq]
      exact hx
    refine ⟨⟨hxp, ?_⟩, ?_⟩
    · rw [mem_preimage, ← hid.proj_eq ⟨x, hx⟩]
      exact ⟨_, hc, rfl⟩
    · rw [mem_ofPred_eq, ← hH ⟨x, hx⟩, ← hlvl]
      exact hh
  · rintro ⟨⟨hxp, hq⟩, hh⟩
    have hpar : x ∈ A.edge.parent := by
      rw [← SetLike.mem_coe, hid.parent_eq]
      exact hxp
    obtain ⟨y, hy, hyx⟩ := hq
    have h2 : A.edge.proj ⟨x, hpar⟩ = y :=
      hid.emb.injective ((hid.proj_eq ⟨x, hpar⟩).trans hyx.symm)
    refine ⟨hpar, by rw [h2]; exact hy, ?_⟩
    rw [hH ⟨x, hpar⟩, hlvl]
    exact hh

omit [TopologicalSpace Bs] in
theorem regionsLinkSrc_of_stage {Rw : Rows W E} (L : RowsRegionLink A D Rw)
    {M₁c pieceB edgeB M₂c M₃c : Set W.Carrier} (hM₁ : zeroCuspComplement A.zero A.cusp = M₁c)
    (hS : D.slimSet = pieceB) (hE : D.edgeSet = edgeB) (hM₂ : M₂c = M₁c \ Topology.relInterior M₁c pieceB)
    (hM₃ : M₃c = M₂c \ Topology.relInterior M₂c edgeB) :
    zeroCuspComplement Rw.zero Rw.cusp = M₁c ∧ slimExcisedRegion Rw.slim = M₂c ∧
      edgeExcisedRegion Rw.slim Rw.edge = M₃c ∧ Rw.circle.region = M₃c := by
  have h2 : D.M₂ = M₂c := by
    change zeroCuspComplement A.zero A.cusp \ Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet = _
    rw [hM₁, hS, hM₂]
  have h3 : D.M₃ = M₃c := by
    change D.M₂ \ Topology.relInterior D.M₂ D.edgeSet = _
    rw [h2, hE, hM₃]
  exact ⟨L.zeroCuspComplement_eq.trans hM₁, L.slimExcisedRegion_eq.trans h2, L.edgeExcisedRegion_eq.trans h3,
    L.circle_region_eq_edgeExcisedRegion.trans h3⟩

end CutSets

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
