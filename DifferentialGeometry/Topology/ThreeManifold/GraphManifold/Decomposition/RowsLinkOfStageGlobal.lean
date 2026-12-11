module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkRelations
public import DifferentialGeometry.Topology.Subtype.Preimage
public import DifferentialGeometry.Topology.RelativeInterior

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

variable {X : Type v} [TopologicalSpace X] {Bs : Type w} [TopologicalSpace Bs]
  {W : CompactCarrier.{u}}

structure StageIdent {k : ℕ} (ψ : X ≃ W.Carrier) (Q : SmoothSubmersion W k) (q : X → Bs)
    (ι : Q.Base → Bs) : Prop where
  emb : Topology.IsEmbedding ι
  proj_eq : ∀ x : Q.parent, ι (Q.proj x) = q (ψ.symm x)
  parent_pre : ∀ p, q p ∈ range ι → ψ p ∈ Q.parent

omit [TopologicalSpace X] in
theorem stageIdent_of_isEmpty {k : ℕ} (ψ : X ≃ W.Carrier) (Q : SmoothSubmersion W k)
    [IsEmpty Q.Base] (q : X → Bs) (ι : Q.Base → Bs) : StageIdent ψ Q q ι where
  emb := Topology.IsEmbedding.of_subsingleton ι
  proj_eq := fun x => isEmptyElim (Q.proj x)
  parent_pre := fun p hp => by
    obtain ⟨c, -⟩ := hp
    exact isEmptyElim c

omit [TopologicalSpace X] in
theorem stageSet {k : ℕ} {ψ : X ≃ W.Carrier} {Q : SmoothSubmersion W k} {q : X → Bs}
    {ι : Q.Base → Bs} (h : StageIdent ψ Q q ι) (S : Set Q.Base) :
    {x | ∃ hx : x ∈ Q.parent, Q.proj ⟨x, hx⟩ ∈ S} = ψ '' (q ⁻¹' (ι '' S)) := by
  exact preimage_subtype_eq_image_preimage_of_isEmbedding (psi := ψ) (P := Q.parent)
    (proj := Q.proj) (q := q) (iota := ι) h.emb h.proj_eq h.parent_pre S

section Edge

variable {ψ : X ≃ W.Carrier} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A} {Rw : Rows W E} {q : X → Bs} {ι : A.edge.Base → Bs}
  {Hs : X → ℝ} {Vc Cc : Set Bs} {lvl : ℝ}

omit [TopologicalSpace X] in
theorem edgeLevelSet (L : RowsEdgeLink A D Rw)
    (hid : StageIdent ψ A.edge.toSmoothSubmersion q ι)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs (ψ.symm x))
    (hV : ι '' (D.edgeBaseOpen : Set A.edge.Base) = Vc) (hlvl : A.edge.level = lvl) :
    ∃ ι' : Rw.edge.Base → Bs, Topology.IsEmbedding ι' ∧ range ι' = Vc ∧
      ι' '' Rw.edge.cbase = ι '' D.C₂ ∧
      (Rw.edge.source : Set W.Carrier) = ψ '' (q ⁻¹' Vc) ∧
      (∀ x : Rw.edge.source, ι' (Rw.edge.proj x) = q (ψ.symm x) ∧
        Rw.edge.height x = Hs (ψ.symm x)) ∧ Rw.edge.level = lvl ∧
      ∀ (Pb : Bs → Prop) (φ : ℝ → Prop), (∀ y, Pb y → y ∈ Vc) →
        Subtype.val '' {x : Rw.edge.source | Pb (ι' (Rw.edge.proj x)) ∧
          φ (Rw.edge.height x)} = ψ '' {p | Pb (q p) ∧ φ (Hs p)} := by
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
  have hsrcX : (Rw.edge.source : Set W.Carrier) = ψ '' (q ⁻¹' Vc) := by
    rw [hsrc, ← hV, ← stageSet hid]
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
    refine ⟨ψ.symm x, ⟨?_, ?_⟩, ψ.apply_symm_apply _⟩
    · rw [← (h5 x).1]
      exact hP
    · rw [← (h5 x).2]
      exact hφ
  · rintro ⟨p, ⟨hP, hφ⟩, rfl⟩
    have hmem : ψ p ∈ (Rw.edge.source : Set W.Carrier) := by
      rw [hsrcX]
      exact ⟨p, hPb _ hP, rfl⟩
    have hx5 := h5 ⟨ψ p, hmem⟩
    simp only [Equiv.symm_apply_apply] at hx5
    exact ⟨⟨ψ p, hmem⟩, ⟨by rw [hx5.1]; exact hP, by rw [hx5.2]; exact hφ⟩, rfl⟩

omit [TopologicalSpace X] in
theorem edgeLink_of_stage (L : RowsEdgeLink A D Rw)
    (hid : StageIdent ψ A.edge.toSmoothSubmersion q ι)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs (ψ.symm x))
    (hV : ι '' (D.edgeBaseOpen : Set A.edge.Base) = Vc) (hlvl : A.edge.level = lvl)
    (hC : ι '' D.C₂ = Cc) (hCV : Cc ⊆ Vc) {edgeSetc : Set X}
    (hE : edgeSetc = q ⁻¹' Cc ∩ {p | Hs p ≤ lvl}) :
    EdgeLink ψ Rw.edge q Hs lvl Vc Cc (q ⁻¹' Vc) edgeSetc := by
  obtain ⟨ι', hemb, hrange, hcb, hsrc, h5, hlv, hgen⟩ := edgeLevelSet L hid hH hV hlvl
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
    rw [hE, show q ⁻¹' Cc ∩ {p | Hs p ≤ lvl} = {p | q p ∈ Cc ∧ Hs p ≤ lvl} from rfl,
      ← h]
    congr 1
    ext x
    simp only [mem_ofPred_eq, ← hcbC, hemb.injective.mem_set_image, hlv]

end Edge

section Circle

variable {ψ : X ≃ W.Carrier} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A} {Rw : Rows W E} {q : X → Bs} {ι : A.circle.Base → Bs}
  {Vc Cc : Set Bs}

omit [TopologicalSpace X] in
theorem circleLink_of_stage (L : RowsCircleLink A D Rw)
    (hid : StageIdent ψ A.circle q ι)
    (hV : ι '' (D.circleBaseOpen : Set A.circle.Base) = Vc) (hC : ι '' D.C₁ = Cc)
    {regc : Set X} (hreg : regc = q ⁻¹' Cc) :
    CircleLink ψ Rw.circle q Vc Cc (q ⁻¹' Vc) regc := by
  obtain ⟨hdom, ⟨e, he, hCb⟩, hregion⟩ := L
  have hemb : Topology.IsEmbedding fun c => ι ((e c : D.circleBaseOpen) : A.circle.Base) :=
    hid.emb.comp (Topology.IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding)
  have hrange : range (fun c => ι ((e c : D.circleBaseOpen) : A.circle.Base)) = Vc := by
    rw [← hV]
    ext y
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, (e c).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm ⟨z, hz⟩, by simp⟩
  have hcb : (fun c => ι ((e c : D.circleBaseOpen) : A.circle.Base)) '' Rw.circle.cbase = Cc := by
    rw [← hC, ← hCb, image_image, image_image]
  have hdomX : (Rw.circle.domain : Set W.Carrier) = ψ '' (q ⁻¹' Vc) := by
    rw [hdom, ← hV, ← stageSet hid]
    ext x
    exact A.circle.mem_restrictParent
  have hproj : ∀ x : Rw.circle.domain,
      ι ((e (Rw.circle.proj x) : D.circleBaseOpen) : A.circle.Base) = q (ψ.symm x) := by
    intro x
    obtain ⟨h, hx⟩ := he x
    rw [hx]
    exact hid.proj_eq ⟨x, h⟩
  refine ⟨_, hemb, hrange, hcb, hdomX, hproj, fun c => ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply _⟩
      have hx' : Rw.circle.proj x = c := hx
      change q (ψ.symm x) = _
      rw [← hproj x, hx']
    · rintro ⟨p, hp, rfl⟩
      have hp' : q p = ι ((e c : D.circleBaseOpen) : A.circle.Base) := hp
      have hmem : ψ p ∈ (Rw.circle.domain : Set W.Carrier) := by
        rw [hdomX]
        refine ⟨p, ?_, rfl⟩
        change q p ∈ Vc
        rw [hp', ← hrange]
        exact mem_range_self c
      have hx := hproj ⟨ψ p, hmem⟩
      simp only [Equiv.symm_apply_apply] at hx
      refine ⟨⟨ψ p, hmem⟩, ?_, rfl⟩
      exact hemb.injective (hx.trans hp')
  · rw [hregion, hreg, ← hC, ← stageSet hid]
    rfl

end Circle

section Slim

variable {ψ : X ≃ W.Carrier} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A} {Rw : Rows W E} {q : X → Bs} {ι : A.slim.Base → Bs}

omit [TopologicalSpace X] in
theorem slimLink_of_stage (L : RowsZeroSlimLink A D Rw)
    (hid : StageIdent ψ A.slim.toSmoothSubmersion q ι) {D₃c : Set Bs}
    (hD : ι '' D.D₃ = D₃c) (compEquiv : Component D.D₃ ≃ Component D₃c)
    (hcomp : ∀ c, ι '' c.1 = (compEquiv c).1) :
    SlimLink ψ Rw.slim (fun c : Component D₃c => q ⁻¹' c.1) (q ⁻¹' D₃c) := by
  obtain ⟨-, -, hun, e, he⟩ := L
  refine ⟨?_, e.trans compEquiv, fun j => ?_⟩
  · rw [hun, ← hD, ← stageSet hid]
    rfl
  · change range (Rw.slim.piece j).map = ψ '' (q ⁻¹' (compEquiv (e j)).1)
    rw [he j, ← hcomp, ← stageSet hid]

end Slim

section Regions

variable {EN HN EN' HN' : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [TopologicalSpace HN']
  {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] {W' : CompactCarrier.{u}}

theorem regionsLink_of_stage {ι : Type*} (ψ : N ≃ₘ⟮I, W'.model⟯ W'.Carrier)
    {A : SmoothDecompositionGeometry W' (Geometrization.GraphPresentation.BoundaryTori.empty W')} {D : CutChoice A}
    {Rw : Rows W' (Geometrization.GraphPresentation.BoundaryTori.empty W')} (L : RowsRegionLink A D Rw)
    {dom : ι → Set N}
    (hz : ∃ σ : Fin A.zero.count ≃ ι, ∀ i, range (A.zero.piece i).map = ψ '' dom (σ i))
    {slimSetc edgeSetc M₁c M₂c M₃c : Set N} (hS : D.slimSet = ψ '' slimSetc)
    (hE : D.edgeSet = ψ '' edgeSetc) (hM₁ : M₁c = (interior (⋃ k, dom k))ᶜ)
    (hM₂ : M₂c = M₁c \ Topology.relInterior M₁c slimSetc) (hM₃ : M₃c = M₂c \ Topology.relInterior M₂c edgeSetc) :
    RegionsLink ψ.toEquiv Rw M₁c M₂c M₃c := by
  obtain ⟨σ, hσ⟩ := hz
  have h1 : zeroCuspComplement A.zero A.cusp = ψ '' M₁c := by
    unfold zeroCuspComplement
    simp only [iUnion_of_empty, union_empty]
    simp only [hσ]
    have hHomeo : IsHomeomorph (ψ : N → W'.Carrier) :=
      ⟨ψ.continuous, ψ.toHomeomorph.isOpenMap, EquivLike.bijective ψ⟩
    rw [σ.surjective.iUnion_comp (fun k => ψ '' dom k), ← image_iUnion, hM₁,
      ← IsHomeomorph.image_interior (f := (ψ : N → W'.Carrier)) hHomeo _,
      show (ψ '' (interior (⋃ k, dom k))ᶜ) = (ψ '' interior (⋃ k, dom k))ᶜ from
        ψ.toEquiv.image_compl _]
  have h2 : D.M₂ = ψ '' M₂c := by
    change zeroCuspComplement A.zero A.cusp \ Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet = _
    rw [h1, hS, hM₂, relInterior_image_diffeomorph ψ, ← image_sdiff (f := (ψ : N → W'.Carrier)) ψ.injective]
  have h3 : D.M₃ = ψ '' M₃c := by
    change D.M₂ \ Topology.relInterior D.M₂ D.edgeSet = _
    rw [h2, hE, hM₃, relInterior_image_diffeomorph ψ, ← image_sdiff (f := (ψ : N → W'.Carrier)) ψ.injective]
  exact ⟨L.zeroCuspComplement_eq.trans h1, L.slimExcisedRegion_eq.trans h2, L.edgeExcisedRegion_eq.trans h3⟩

end Regions

section CutSets

variable {ψ : X ≃ W.Carrier} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A} {Bs' : Type w} [TopologicalSpace Bs']

omit [TopologicalSpace X] in
theorem slimSetW_of_stage {q : X → Bs'} {ι : A.slim.Base → Bs'}
    (hid : StageIdent ψ A.slim.toSmoothSubmersion q ι) {D₃c : Set Bs'} (hD : ι '' D.D₃ = D₃c) :
    D.slimSet = ψ '' (q ⁻¹' D₃c) := by
  rw [← hD, ← stageSet hid]
  rfl

omit [TopologicalSpace X] in
theorem edgeSetW_of_stage {q : X → Bs'} {ι : A.edge.Base → Bs'} {Hs : X → ℝ} {lvl : ℝ}
    {Cc : Set Bs'} (hid : StageIdent ψ A.edge.toSmoothSubmersion q ι)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs (ψ.symm x)) (hlvl : A.edge.level = lvl)
    (hC : ι '' D.C₂ = Cc) : D.edgeSet = ψ '' (q ⁻¹' Cc ∩ {p | Hs p ≤ lvl}) := by
  ext x
  constructor
  · rintro ⟨hx, hc, hh⟩
    refine ⟨ψ.symm x, ⟨?_, ?_⟩, ψ.apply_symm_apply x⟩
    · rw [mem_preimage, ← hid.proj_eq ⟨x, hx⟩, ← hC]
      exact ⟨_, hc, rfl⟩
    · change Hs (ψ.symm x) ≤ lvl
      rw [← hH ⟨x, hx⟩, ← hlvl]
      exact hh
  · rintro ⟨p, ⟨hq, hh⟩, rfl⟩
    rw [← hC] at hq
    obtain ⟨y, hy, hyp⟩ := hq
    have hpar : ψ p ∈ A.edge.parent := hid.parent_pre p ⟨y, hyp⟩
    refine ⟨hpar, ?_, ?_⟩
    · have h1 := hid.proj_eq ⟨ψ p, hpar⟩
      rw [ψ.symm_apply_apply] at h1
      have h2 : A.edge.proj ⟨ψ p, hpar⟩ = y := hid.emb.injective (h1.trans hyp.symm)
      rw [h2]
      exact hy
    · have h3 := hH ⟨ψ p, hpar⟩
      rw [ψ.symm_apply_apply] at h3
      change A.edge.height ⟨ψ p, hpar⟩ ≤ A.edge.level
      rw [h3, hlvl]
      exact hh

end CutSets

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
