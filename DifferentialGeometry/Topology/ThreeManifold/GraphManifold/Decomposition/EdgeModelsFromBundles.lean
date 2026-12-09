module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCertFields2
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleCutFactsFromBundles
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageGlobal
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage
public import DifferentialGeometry.Topology.Connected.EmbeddingComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance diskChartsModels : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

section Setup

variable (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
  (P : EdgeBundle W) (R : CircleBundle W) (hP : P.cbase.Nonempty) (K₃ D₃ : Set Sl.Base)
  (hK : IsCompact K₃) (hD : IsCompact D₃) (hD₃ : D₃ = K₃ ∩ Sl.C₃)
  (hreq : Sl.slabImage ∪ Sl.facePoints ⊆ interior K₃)
  (hfaces : Disjoint (frontier K₃) Sl.facePoints)

abbrev edgeBundleOfBundles : EdgeBundle W :=
  edgeBundleOfCut (SmoothDecompositionGeometry.ofBundles Z C Sl P R)
    (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces)
    (edgeCutFacts_ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces)

theorem disk_ofBundles (c : (⊤ : TopologicalSpace.Opens P.Base)) :
    (edgeBundleOfBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).disk c = P.disk c.1 := by
  ext z
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨(EdgeHeightSubmersion.ofBundle P).restrictIncl ⊤ x, ⟨congrArg Subtype.val h1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨y.1, (EdgeHeightSubmersion.ofBundle P).mem_restrictParent_of y.2
      (TopologicalSpace.Opens.mem_top _)⟩, ⟨Subtype.ext h1, h2⟩, rfl⟩

theorem rim_ofBundles (c : (⊤ : TopologicalSpace.Opens P.Base)) :
    (edgeBundleOfBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).rim c = P.rim c.1 := by
  ext z
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨(EdgeHeightSubmersion.ofBundle P).restrictIncl ⊤ x, ⟨congrArg Subtype.val h1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨y.1, (EdgeHeightSubmersion.ofBundle P).mem_restrictParent_of y.2
      (TopologicalSpace.Opens.mem_top _)⟩, ⟨Subtype.ext h1, h2⟩, rfl⟩

theorem edgePiece_ofBundles :
    (edgeBundleOfBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).edgePiece = P.edgePiece := by
  ext z
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨(EdgeHeightSubmersion.ofBundle P).restrictIncl ⊤ x, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨y.1, (EdgeHeightSubmersion.ofBundle P).mem_restrictParent_of y.2
      (TopologicalSpace.Opens.mem_top _)⟩, ⟨h1, h2⟩, rfl⟩

theorem vertical_ofBundles :
    (edgeBundleOfBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).vertical = P.vertical := by
  ext z
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨(EdgeHeightSubmersion.ofBundle P).restrictIncl ⊤ x, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨y.1, (EdgeHeightSubmersion.ofBundle P).mem_restrictParent_of y.2
      (TopologicalSpace.Opens.mem_top _)⟩, ⟨h1, h2⟩, rfl⟩

end Setup

section Components

def baseComponentEquiv {B : Type u} [TopologicalSpace B] (S : Set B) :
    Component S ≃ Component (Subtype.val ⁻¹' S : Set (⊤ : TopologicalSpace.Opens B)) :=
  (actualComponentEquivOfEq (image_preimage_eq_of_subset
    (fun c _ => ⟨⟨c, TopologicalSpace.Opens.mem_top c⟩, rfl⟩) :
      Subtype.val '' (Subtype.val ⁻¹' S : Set (⊤ : TopologicalSpace.Opens B)) = S).symm).trans
    (actualComponentEquiv Subtype.val
      (⊤ : TopologicalSpace.Opens B).isOpen.isOpenEmbedding_subtypeVal.isEmbedding _).symm

theorem baseComponentEquiv_val {B : Type u} [TopologicalSpace B] (S : Set B)
    (C : Component S) : (baseComponentEquiv S C).1 = Subtype.val ⁻¹' C.1 := by
  change Subtype.val ⁻¹' (actualComponentEquivOfEq _ C).1 = _
  rw [actualComponentEquivOfEq_val]
  rfl

def frontierOpensEquiv {B : Type u} [TopologicalSpace B] (S : Set B) :
    {c : B // c ∈ frontier S} ≃
      {c : (⊤ : TopologicalSpace.Opens B) // c ∈ frontier (Subtype.val ⁻¹' S : Set _)} :=
  have hopen : IsOpenMap (Subtype.val : (⊤ : TopologicalSpace.Opens B) → B) :=
    (⊤ : TopologicalSpace.Opens B).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have h := hopen.preimage_frontier_eq_frontier_preimage continuous_subtype_val S
  { toFun := fun e => ⟨⟨e.1, TopologicalSpace.Opens.mem_top _⟩, by
      rw [← h]
      exact e.2⟩
    invFun := fun e => ⟨e.1.1, by
      have h2 : e.1 ∈ Subtype.val ⁻¹' frontier S := by
        rw [h]
        exact e.2
      exact h2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }


end Components

section Models

variable (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
  (P : EdgeBundle W) (R : CircleBundle W) (hP : P.cbase.Nonempty) (K₃ D₃ : Set Sl.Base)
  (hK : IsCompact K₃) (hD : IsCompact D₃) (hD₃ : D₃ = K₃ ∩ Sl.C₃)
  (hreq : Sl.slabImage ∪ Sl.facePoints ⊆ interior K₃)
  (hfaces : Disjoint (frontier K₃) Sl.facePoints)

theorem wholeComponent_ofBundles (C' : Component P.cbase) :
    (edgeBundleOfBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).wholeComponent
      (baseComponentEquiv P.cbase C') = P.wholeComponent C' := by
  have hv := Set.ext_iff.1 (baseComponentEquiv_val P.cbase C')
  ext z
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨(EdgeHeightSubmersion.ofBundle P).restrictIncl ⊤ x, ⟨(hv _).1 h1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨y.1, (EdgeHeightSubmersion.ofBundle P).mem_restrictParent_of y.2
      (TopologicalSpace.Opens.mem_top _)⟩, ⟨(hv _).2 h1, h2⟩, rfl⟩

theorem wholeVertical_ofBundles (C' : Component P.cbase) :
    (edgeBundleOfBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).wholeVertical
      (baseComponentEquiv P.cbase C') = P.wholeVertical C' := by
  have hv := Set.ext_iff.1 (baseComponentEquiv_val P.cbase C')
  ext z
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨(EdgeHeightSubmersion.ofBundle P).restrictIncl ⊤ x, ⟨(hv _).1 h1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨y.1, (EdgeHeightSubmersion.ofBundle P).mem_restrictParent_of y.2
      (TopologicalSpace.Opens.mem_top _)⟩, ⟨(hv _).2 h1, h2⟩, rfl⟩

theorem fibre_ofBundles
    (hsat : (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).M₃ =
      (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).circleRegion)
    (c : (⊤ : TopologicalSpace.Opens R.Base)) :
    (circleBundleOfCut (SmoothDecompositionGeometry.ofBundles Z C Sl P R)
      (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces)
      (circleCutFactsOfBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces hsat)).fibre c =
        R.fibre c.1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(SmoothSubmersion.ofCircleBundle R).restrictIncl ⊤ x, congrArg Subtype.val hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.1, (SmoothSubmersion.ofCircleBundle R).mem_restrictParent_of y.2
      (TopologicalSpace.Opens.mem_top _)⟩, Subtype.ext hy, rfl⟩

def edgeModelsOfBundles (M : EdgeComponentModels P) :
    EdgeComponentModels (edgeBundleOfBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces) where
  intervalCount := M.intervalCount
  circleCount := M.circleCount
  componentEquiv := M.componentEquiv.trans (baseComponentEquiv P.cbase)
  intervalBase i t := ⟨M.intervalBase i t, TopologicalSpace.Opens.mem_top _⟩
  intervalBase_embedding i :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_codRestrict_opens
      (M.intervalBase_embedding i) ⊤
      (fun t => TopologicalSpace.Opens.mem_top _)
  intervalBase_range i := by
    have hv : ((M.componentEquiv.trans (baseComponentEquiv P.cbase)) (.inl i)).1 =
        Subtype.val ⁻¹' (M.componentEquiv (.inl i)).1 := baseComponentEquiv_val _ _
    refine Eq.trans ?_ hv.symm
    ext c
    constructor
    · rintro ⟨t, rfl⟩
      change M.intervalBase i t ∈ (M.componentEquiv (.inl i)).1
      rw [← M.intervalBase_range i]
      exact ⟨t, rfl⟩
    · intro hc
      have hc' : c.1 ∈ range (M.intervalBase i) := by
        rw [M.intervalBase_range i]
        exact hc
      obtain ⟨t, ht⟩ := hc'
      exact ⟨t, Subtype.ext ht⟩
  circleBase j z := ⟨M.circleBase j z, TopologicalSpace.Opens.mem_top _⟩
  circleBase_embedding j :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_codRestrict_opens
      (M.circleBase_embedding j) ⊤
      (fun t => TopologicalSpace.Opens.mem_top _)
  circleBase_range j := by
    have hv : ((M.componentEquiv.trans (baseComponentEquiv P.cbase)) (.inr j)).1 =
        Subtype.val ⁻¹' (M.componentEquiv (.inr j)).1 := baseComponentEquiv_val _ _
    refine Eq.trans ?_ hv.symm
    ext c
    constructor
    · rintro ⟨t, rfl⟩
      change M.circleBase j t ∈ (M.componentEquiv (.inr j)).1
      rw [← M.circleBase_range j]
      exact ⟨t, rfl⟩
    · intro hc
      have hc' : c.1 ∈ range (M.circleBase j) := by
        rw [M.circleBase_range j]
        exact hc
      obtain ⟨t, ht⟩ := hc'
      exact ⟨t, Subtype.ext ht⟩
  endpointEquiv := M.endpointEquiv.trans (frontierOpensEquiv P.cbase)
  endpointEquiv_apply i b := Subtype.ext (M.endpointEquiv_apply i b)
  intervalTriv := M.intervalTriv
  intervalTriv_range i := (M.intervalTriv_range i).trans
    (wholeComponent_ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces
      (M.componentEquiv (.inl i))).symm
  intervalTriv_proj i w t := by
    obtain ⟨hx, h⟩ := M.intervalTriv_proj i w t
    exact ⟨(EdgeHeightSubmersion.ofBundle P).mem_restrictParent_of hx
      (TopologicalSpace.Opens.mem_top _), Subtype.ext h⟩
  intervalTriv_disk i t := (M.intervalTriv_disk i t).trans
    (disk_ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces
      ⟨M.intervalBase i t, TopologicalSpace.Opens.mem_top _⟩).symm
  intervalTriv_rim i t := (M.intervalTriv_rim i t).trans
    (rim_ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces
      ⟨M.intervalBase i t, TopologicalSpace.Opens.mem_top _⟩).symm
  circleTriv := M.circleTriv
  circleTriv_smooth := M.circleTriv_smooth
  circleTriv_mfderiv := M.circleTriv_mfderiv
  circleTriv_injective := M.circleTriv_injective
  circleTriv_range j := (M.circleTriv_range j).trans
    (wholeComponent_ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces
      (M.componentEquiv (.inr j))).symm
  circleTriv_proj j w z := by
    obtain ⟨hx, h⟩ := M.circleTriv_proj j w z
    exact ⟨(EdgeHeightSubmersion.ofBundle P).mem_restrictParent_of hx
      (TopologicalSpace.Opens.mem_top _), Subtype.ext h⟩
  circleTriv_disk j z := (M.circleTriv_disk j z).trans
    (disk_ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces
      ⟨M.circleBase j z, TopologicalSpace.Opens.mem_top _⟩).symm
  circleTriv_rim j z := (M.circleTriv_rim j z).trans
    (rim_ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces
      ⟨M.circleBase j z, TopologicalSpace.Opens.mem_top _⟩).symm

end Models

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
