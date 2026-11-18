module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportFaces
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

def Junctions.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
    {S : SlimPieces W₀ Z C} {P : EdgeBundle W₀} {R : CircleBundle W₀}
    (J : Junctions W₀ E Z C S P R) :
    Junctions W₁ (E.transport74 e) (Z.mapCarrier e) (C.mapCarrier e) (S.mapCarrier e)
      (P.mapCarrier e hk) (R.mapCarrier e) where
  cover := by
    have h : (⋃ a, allPieces (S.mapCarrier e) (P.mapCarrier e hk) (R.mapCarrier e) a) =
        e '' ⋃ a, allPieces S P R a := by
      rw [image_iUnion]
      exact iUnion_congr fun a => allPieces_mapCarrier e hk S P R a
    rw [h, J.cover, image_univ]
    exact (EquivLike.bijective e).2.range_eq
  interiors_disjoint a a' haa' := by
    dsimp only
    have hHomeo : IsHomeomorph (e : W₀.Carrier → W₁.Carrier) :=
      ⟨e.continuous, e.toHomeomorph.isOpenMap, EquivLike.bijective e⟩
    rw [allPieces_mapCarrier e hk S P R a, allPieces_mapCarrier e hk S P R a',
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
    rw [EdgeBundle.mapCarrier_disk e hk P x.1, residualSet_mapCarrier]
    exact image_mono (J.horizontal_disk x)
  edge_faces F' := by
    obtain ⟨F, rfl⟩ : ∃ F, S.residualFaceToMap e F = F' :=
      ⟨S.residualFaceOfMap e F', (S.residualFaceEquiv e).right_inv F'⟩
    have h1 : (⋃ (x : (P.mapCarrier e hk).EdgeEnd)
        (_ : S.residualFaceToMap e (J.horizontal x) = S.residualFaceToMap e F), (P.mapCarrier e hk).disk x.1) =
        e '' ⋃ (x : P.EdgeEnd) (_ : J.horizontal x = F), P.disk x.1 := by
      rw [image_iUnion]
      refine iUnion_congr fun x => ?_
      rw [image_iUnion]
      exact iUnion_congr_Prop (S.residualFaceEquiv e).apply_eq_iff_eq fun _ =>
        EdgeBundle.mapCarrier_disk e hk P x.1
    rw [h1, EdgeBundle.mapCarrier_edgePiece, residualSet_mapCarrier,
      ← image_inter (EquivLike.injective e), J.edge_faces F]
  rimBase := J.rimBase
  rimBase_smooth := J.rimBase_smooth
  rim_fibre c hc :=
    (EdgeBundle.mapCarrier_rim e hk P c).trans
      ((congrArg (fun s => e '' s) (J.rim_fibre c hc)).trans
        (CircleBundle.mapCarrier_fibre e R (J.rimBase c)).symm)
  edge_region := by
    rw [EdgeBundle.mapCarrier_edgePiece, CircleBundle.mapCarrier_region,
      ← image_inter (EquivLike.injective e), J.edge_region,
      EdgeBundle.mapCarrier_vertical]
  local_faces c hc := by
    obtain ⟨U, hcU, L, φ, hL1, hL2, hφ, hsurj, hcb⟩ := J.local_faces c hc
    refine ⟨U, hcU, L.map (circleFaceLabelEquiv e hk S P).toEmbedding,
      fun f' => φ ((circleFaceLabelEquiv e hk S P).symm f'), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_map]
      exact hL1
    · rw [Finset.card_map]
      exact hL2
    · intro f' hf'
      obtain ⟨f, rfl⟩ := (circleFaceLabelEquiv e hk S P).surjective f'
      have hf : f ∈ L := (Finset.mem_map' _).mp hf'
      obtain ⟨h1, h2, h3⟩ := hφ f hf
      simp only [Equiv.symm_apply_apply]
      refine ⟨h1, h2, h3.trans ?_⟩
      ext c'
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [CircleBundle.mapCarrier_fibre, circleFaceSet_mapCarrier,
        image_subset_image_iff (EquivLike.injective e)]
    · intro v
      obtain ⟨w, hw⟩ := hsurj fun f => v ⟨circleFaceLabelEquiv e hk S P f.1,
        Finset.mem_map_of_mem (circleFaceLabelEquiv e hk S P).toEmbedding f.2⟩
      refine ⟨w, ?_⟩
      funext f'
      have hf'' := congrFun hw ⟨(circleFaceLabelEquiv e hk S P).symm f'.1,
        Finset.mem_map_equiv.mp f'.2⟩
      exact hf''.trans (congrArg v (Subtype.ext ((circleFaceLabelEquiv e hk S P).apply_symm_apply f'.1)))
    · refine hcb.trans ?_
      ext c'
      refine and_congr_right fun _ => ⟨fun h f' hf' => h _ (Finset.mem_map_equiv.mp hf'),
        fun h f hf => ?_⟩
      have := h (circleFaceLabelEquiv e hk S P f)
        (Finset.mem_map_of_mem (circleFaceLabelEquiv e hk S P).toEmbedding hf)
      simpa using this
  region_eq := by
    rw [edgeExcisedRegion_mapCarrier e hk S P, J.region_eq, CircleBundle.mapCarrier_region]
  frontier_slimExcisedRegion_eq_residualBoundary := by
    have hHomeo : IsHomeomorph (e : W₀.Carrier → W₁.Carrier) :=
      ⟨e.continuous, e.toHomeomorph.isOpenMap, EquivLike.bijective e⟩
    rw [slimExcisedRegion_mapCarrier,
      ← IsHomeomorph.image_frontier (f := (e : W₀.Carrier → W₁.Carrier)) hHomeo _,
      J.frontier_slimExcisedRegion_eq_residualBoundary, residualBoundary_mapCarrier]
  region_boundary := by
    rw [CircleBundle.mapCarrier_region, residualBoundary_mapCarrier,
      EdgeBundle.mapCarrier_horizontalDisks, relInterior_image_diffeomorph e,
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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
