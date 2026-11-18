module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportEdgeCrossKind
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

attribute [local instance] diskChartsBase

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}

def Junctions.mapCarrierCrossKind (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
    {S : SlimPieces W₀ Z C} {P : EdgeBundle W₀} {R : CircleBundle W₀}
    (J : Junctions W₀ E Z C S P R) :
    Junctions W₁ (E.transport74 e) (Z.mapCarrier e) (C.mapCarrier e) (S.mapCarrier e)
      (P.mapCarrierCrossKind e) (R.mapCarrier e) where
  cover := by
    have h : (⋃ a, allPieces (S.mapCarrier e) (P.mapCarrierCrossKind e) (R.mapCarrier e) a) =
        e '' ⋃ a, allPieces S P R a := by
      rw [image_iUnion]
      exact iUnion_congr fun a => allPieces_mapCarrierCrossKind e S P R a
    rw [h, J.cover, image_univ]
    exact (EquivLike.bijective e).2.range_eq
  interiors_disjoint a a' haa' := by
    dsimp only
    have hHomeo : IsHomeomorph (e : W₀.Carrier → W₁.Carrier) :=
      ⟨e.continuous, e.toHomeomorph.isOpenMap, EquivLike.bijective e⟩
    rw [allPieces_mapCarrierCrossKind e S P R a, allPieces_mapCarrierCrossKind e S P R a',
      ← IsHomeomorph.image_interior (f := (e : W₀.Carrier → W₁.Carrier)) hHomeo _,
      ← IsHomeomorph.image_interior (f := (e : W₀.Carrier → W₁.Carrier)) hHomeo _]
    exact (disjoint_image_iff e.injective).mpr (J.interiors_disjoint haa')
  shared_eq x F hxF := by
    have h := J.shared_eq (slimEndOfMap e S.model x) F hxF
    rw [endSet_mapCarrier_of, h]
    exact (neighbourSet_mapCarrier e F).symm
  zero_cusp_disjoint i b := by
    rw [ZeroDomains.mapCarrier_range e Z i, (C.mapCarrier_range e b).1]
    exact (disjoint_image_iff e.injective).mpr (J.zero_cusp_disjoint i b)
  horizontal x := S.residualFaceToMap e (J.horizontal x)
  horizontal_disk x := by
    rw [EdgeBundle.mapCarrierCrossKind_disk e P x.1, residualSet_mapCarrier]
    exact image_mono (J.horizontal_disk x)
  edge_faces F' := by
    obtain ⟨F, rfl⟩ : ∃ F, S.residualFaceToMap e F = F' :=
      ⟨S.residualFaceOfMap e F', (S.residualFaceEquiv e).right_inv F'⟩
    have h1 : (⋃ (x : (P.mapCarrierCrossKind e).EdgeEnd)
        (_ : S.residualFaceToMap e (J.horizontal x) = S.residualFaceToMap e F),
          (P.mapCarrierCrossKind e).disk x.1) =
        e '' ⋃ (x : P.EdgeEnd) (_ : J.horizontal x = F), P.disk x.1 := by
      rw [image_iUnion]
      refine iUnion_congr fun x => ?_
      rw [image_iUnion]
      exact iUnion_congr_Prop (S.residualFaceEquiv e).apply_eq_iff_eq fun _ =>
        EdgeBundle.mapCarrierCrossKind_disk e P x.1
    rw [h1, EdgeBundle.mapCarrierCrossKind_edgePiece, residualSet_mapCarrier,
      ← image_inter (EquivLike.injective e), J.edge_faces F]
  rimBase := J.rimBase
  rimBase_smooth := J.rimBase_smooth
  rim_fibre c hc :=
    (EdgeBundle.mapCarrierCrossKind_rim e P c).trans
      ((congrArg (fun s => e '' s) (J.rim_fibre c hc)).trans
        (CircleBundle.mapCarrier_fibre e R (J.rimBase c)).symm)
  edge_region := by
    rw [EdgeBundle.mapCarrierCrossKind_edgePiece, CircleBundle.mapCarrier_region,
      ← image_inter (EquivLike.injective e), J.edge_region,
      EdgeBundle.mapCarrierCrossKind_vertical]
  local_faces c hc := by
    obtain ⟨U, hcU, L, φ, hL1, hL2, hφ, hsurj, hcb⟩ := J.local_faces c hc
    refine ⟨U, hcU, L.map (labelEquivCrossKind e S P).toEmbedding,
      fun f' => φ ((labelEquivCrossKind e S P).symm f'), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_map]
      exact hL1
    · rw [Finset.card_map]
      exact hL2
    · intro f' hf'
      obtain ⟨f, rfl⟩ := (labelEquivCrossKind e S P).surjective f'
      have hf : f ∈ L := (Finset.mem_map' _).mp hf'
      obtain ⟨h1, h2, h3⟩ := hφ f hf
      simp only [Equiv.symm_apply_apply]
      refine ⟨h1, h2, h3.trans ?_⟩
      ext c'
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [CircleBundle.mapCarrier_fibre, circleFaceSet_mapCarrierCrossKind,
        image_subset_image_iff (EquivLike.injective e)]
    · intro v
      obtain ⟨w, hw⟩ := hsurj fun f => v ⟨labelEquivCrossKind e S P f.1,
        Finset.mem_map_of_mem (labelEquivCrossKind e S P).toEmbedding f.2⟩
      refine ⟨w, ?_⟩
      funext f'
      have hf'' := congrFun hw ⟨(labelEquivCrossKind e S P).symm f'.1,
        Finset.mem_map_equiv.mp f'.2⟩
      exact hf''.trans (congrArg v (Subtype.ext ((labelEquivCrossKind e S P).apply_symm_apply f'.1)))
    · refine hcb.trans ?_
      ext c'
      refine and_congr_right fun _ => ⟨fun h f' hf' => h _ (Finset.mem_map_equiv.mp hf'),
        fun h f hf => ?_⟩
      have := h (labelEquivCrossKind e S P f)
        (Finset.mem_map_of_mem (labelEquivCrossKind e S P).toEmbedding hf)
      simpa using this
  region_eq := by
    rw [edgeExcisedRegion_mapCarrierCrossKind e S P, J.region_eq, CircleBundle.mapCarrier_region]
  frontier_slimExcisedRegion_eq_residualBoundary := by
    have hHomeo : IsHomeomorph (e : W₀.Carrier → W₁.Carrier) :=
      ⟨e.continuous, e.toHomeomorph.isOpenMap, EquivLike.bijective e⟩
    rw [slimExcisedRegion_mapCarrier,
      ← IsHomeomorph.image_frontier (f := (e : W₀.Carrier → W₁.Carrier)) hHomeo _,
      J.frontier_slimExcisedRegion_eq_residualBoundary, residualBoundary_mapCarrier]
  region_boundary := by
    rw [CircleBundle.mapCarrier_region, residualBoundary_mapCarrier,
      EdgeBundle.mapCarrierCrossKind_horizontalDisks, relInterior_image_diffeomorph e,
      ← image_inter (EquivLike.injective e), J.region_boundary,
      image_sdiff (EquivLike.injective e)]
  slim_union_inter_slimExcisedRegion_eq_iUnion_endSet := by
    rw [S.mapCarrier_union e, slimExcisedRegion_mapCarrier,
      ← image_inter (EquivLike.injective e), J.slim_union_inter_slimExcisedRegion_eq_iUnion_endSet,
      iUnion_newEnd_mapCarrier]
  shared_removed σ := by
    have h := J.shared_removed ⟨slimEndOfMap e S.model σ.1, σ.2⟩
    rw [zeroCuspComplement_mapCarrier, S.mapCarrier_union e, relInterior_image_diffeomorph e,
      endSet_mapCarrier_of]
    exact image_mono h

def LabelledCornerTubes.mapCarrierCrossKind (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
    {S : SlimPieces W₀ Z C} {P : EdgeBundle W₀} {R : CircleBundle W₀}
    {J : Junctions W₀ E Z C S P R} (T : LabelledCornerTubes J) :
    LabelledCornerTubes (J.mapCarrierCrossKind e) where
  base x := T.base x
  rimBase_mem x := T.rimBase_mem x
  chart x := T.chart x
  chart_source x := T.chart_source x
  chart_center x := T.chart_center x
  tube_source x :=
    (subset_of_eq (CircleBundle.mapCarrier_tube e R _)).trans (image_mono (T.tube_source x))
  tube_near x :=
    (subset_of_eq (CircleBundle.mapCarrier_tube e R _)).trans
      ((image_mono (T.tube_near x)).trans
        (subset_of_eq (residualNear_mapCarrier e S (J.horizontal x)).symm))
  height_eq x z hz := by
    obtain ⟨hx, h⟩ := T.height_eq x (e.restrictOpens R.domain z) hz
    exact ⟨⟨e.symm z.1, hx, e.apply_symm_apply _⟩, h⟩
  face_eq x z hz :=
    (T.face_eq x (e.restrictOpens R.domain z) hz).trans
      (congrFun (residualFn_mapCarrier e S (J.horizontal x)).symm z.1)
  descended x := T.descended x
  descended_smooth x := T.descended_smooth x
  descended_regular x := T.descended_regular x
  descended_eq x z hz := by
    obtain ⟨hx, h⟩ := T.descended_eq x (e.restrictOpens R.domain z) hz
    exact ⟨⟨e.symm z.1, hx, e.apply_symm_apply _⟩,
      (congrFun (residualFn_mapCarrier e S (J.horizontal x)) z.1).trans h⟩
  vertex_side {x} {z} hz := by
    refine Iff.trans ?_ (T.vertex_side (e := x) (x := e.restrictOpens R.domain z) hz)
    change (z : W₁.Carrier) ∈ (S.mapCarrier e).rowSet ((S.mapCarrier e).residualOwner
      (S.residualFaceToMap e (J.horizontal x))) ↔ _
    rw [residualOwner_mapCarrier, rowSet_mapCarrier]
    change (z : W₁.Carrier) ∈ e.toEquiv '' S.rowSet (S.residualOwner (J.horizontal x)) ↔
      e.toEquiv.symm (z : W₁.Carrier) ∈ S.rowSet (S.residualOwner (J.horizontal x))
    exact Set.mem_image_equiv
  edge_side {x} {z} hz := by
    refine Iff.trans ?_ (T.edge_side (e := x) (x := e.restrictOpens R.domain z) hz)
    exact (Iff.of_eq (congrArg (fun s => (z : W₁.Carrier) ∈ s)
      (EdgeBundle.mapCarrierCrossKind_wholeComponent e P (show P.EdgeEnd from x).component))).trans
      (by
        change (z : W₁.Carrier) ∈ e.toEquiv '' P.wholeComponent x.component ↔
          e.toEquiv.symm (z : W₁.Carrier) ∈ P.wholeComponent x.component
        exact Set.mem_image_equiv)
  region_side {x} {z} hz := by
    refine Iff.trans ?_ (T.region_side (e := x) (x := e.restrictOpens R.domain z) hz)
    rw [CircleBundle.mapCarrier_region]
    change (z : W₁.Carrier) ∈ e.toEquiv '' R.region ↔
      e.toEquiv.symm (z : W₁.Carrier) ∈ R.region
    exact Set.mem_image_equiv

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
