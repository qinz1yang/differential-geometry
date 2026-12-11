module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

@[expose] public section

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section EdgeHandleTransport

attribute [local instance] diskCharts

variable {W₀ W₁ : CompactCarrier.{u}}

def EdgeHandle.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (H : EdgeHandle W₀) : EdgeHandle W₁ where
  map := e ∘ H.map
  smooth := e.contMDiff.comp H.smooth
  mfderiv_bijective p := by
    have hd := (H.smooth p).mdifferentiableAt (by simp)
    have he : MDifferentiableAt W₀.model W₁.model e (H.map p) := e.mdifferentiable (by simp) _
    rw [mfderiv_comp p he hd]
    exact (Diffeomorph.isInvertible_mfderiv (x := H.map p) e (by simp)).bijective.comp (H.mfderiv_bijective p)
  injective := e.injective.comp H.injective
  interior := by
    rw [range_comp]
    exact (image_mono H.interior).trans (le_of_eq
      (show e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) from
        e.image_interior (by simp)))

end EdgeHandleTransport

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}

section EdgeModelsTransport

attribute [local instance] diskChartsEdges

def EdgeComponentModels.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {P : EdgeBundle W₀} (M : EdgeComponentModels P) :
    EdgeComponentModels (P.mapCarrier e) where
  intervalCount := M.intervalCount
  circleCount := M.circleCount
  componentEquiv := M.componentEquiv
  intervalBase := M.intervalBase
  intervalBase_embedding := M.intervalBase_embedding
  intervalBase_range := M.intervalBase_range
  circleBase := M.circleBase
  circleBase_embedding := M.circleBase_embedding
  circleBase_range := M.circleBase_range
  endpointEquiv := M.endpointEquiv
  endpointEquiv_apply := M.endpointEquiv_apply
  intervalTriv i := (M.intervalTriv i).mapCarrier e
  intervalTriv_range i := by
    have h := e.image_restrictOpens P.source
      (fun y => P.proj y ∈ (M.componentEquiv (.inl i)).1 ∧ P.height y ≤ P.level)
    change range (e ∘ (M.intervalTriv i).map) = Subtype.val '' {x : e.imageOpens P.source |
      P.proj (e.restrictOpens P.source x) ∈ (M.componentEquiv (.inl i)).1 ∧
        P.height (e.restrictOpens P.source x) ≤ P.level}
    rw [h, range_comp, M.intervalTriv_range i]
    rfl
  intervalTriv_proj i w t := by
    obtain ⟨hx0, hp⟩ := M.intervalTriv_proj i w t
    refine ⟨mem_image_of_mem e hx0, ?_⟩
    change P.proj (e.restrictOpens P.source ⟨e ((M.intervalTriv i).map (w, t)), _⟩) = _
    convert hp using 2
    exact Subtype.ext (e.symm_apply_apply _)
  intervalTriv_disk i t := by
    have h := e.image_restrictOpens P.source
      (fun y => P.proj y = M.intervalBase i t ∧ P.height y ≤ P.level)
    change range (e ∘ fun w => (M.intervalTriv i).map (w, t)) =
      Subtype.val '' {x : e.imageOpens P.source |
        P.proj (e.restrictOpens P.source x) = M.intervalBase i t ∧
          P.height (e.restrictOpens P.source x) ≤ P.level}
    rw [h, range_comp, M.intervalTriv_disk i t]
    rfl
  intervalTriv_rim i t := by
    have h := e.image_restrictOpens P.source
      (fun y => P.proj y = M.intervalBase i t ∧ P.height y = P.level)
    change (e ∘ fun w => (M.intervalTriv i).map (w, t)) '' diskRim =
      Subtype.val '' {x : e.imageOpens P.source |
        P.proj (e.restrictOpens P.source x) = M.intervalBase i t ∧
          P.height (e.restrictOpens P.source x) = P.level}
    rw [h, image_comp, M.intervalTriv_rim i t]
    rfl
  circleTriv j := e ∘ M.circleTriv j
  circleTriv_smooth j := e.contMDiff.comp (M.circleTriv_smooth j)
  circleTriv_mfderiv j p := by
    have hd := (M.circleTriv_smooth j p).mdifferentiableAt (by simp)
    have he : MDifferentiableAt W₀.model W₁.model e (M.circleTriv j p) :=
      e.mdifferentiable (by simp) _
    rw [mfderiv_comp p he hd]
    exact (Diffeomorph.isInvertible_mfderiv (x := M.circleTriv j p) e (by simp)).bijective.comp (M.circleTriv_mfderiv j p)
  circleTriv_injective j := e.injective.comp (M.circleTriv_injective j)
  circleTriv_range j := by
    have h := e.image_restrictOpens P.source
      (fun y => P.proj y ∈ (M.componentEquiv (.inr j)).1 ∧ P.height y ≤ P.level)
    change range (e ∘ M.circleTriv j) = Subtype.val '' {x : e.imageOpens P.source |
      P.proj (e.restrictOpens P.source x) ∈ (M.componentEquiv (.inr j)).1 ∧
        P.height (e.restrictOpens P.source x) ≤ P.level}
    rw [h, range_comp, M.circleTriv_range j]
    rfl
  circleTriv_proj j w z := by
    obtain ⟨hx0, hp⟩ := M.circleTriv_proj j w z
    refine ⟨mem_image_of_mem e hx0, ?_⟩
    change P.proj (e.restrictOpens P.source ⟨e (M.circleTriv j (w, z)), _⟩) = _
    convert hp using 2
    exact Subtype.ext (e.symm_apply_apply _)
  circleTriv_disk j z := by
    have h := e.image_restrictOpens P.source
      (fun y => P.proj y = M.circleBase j z ∧ P.height y ≤ P.level)
    change range (e ∘ fun w => M.circleTriv j (w, z)) =
      Subtype.val '' {x : e.imageOpens P.source |
        P.proj (e.restrictOpens P.source x) = M.circleBase j z ∧
          P.height (e.restrictOpens P.source x) ≤ P.level}
    rw [h, range_comp, M.circleTriv_disk j z]
    rfl
  circleTriv_rim j z := by
    have h := e.image_restrictOpens P.source
      (fun y => P.proj y = M.circleBase j z ∧ P.height y = P.level)
    change (e ∘ fun w => M.circleTriv j (w, z)) '' diskRim =
      Subtype.val '' {x : e.imageOpens P.source |
        P.proj (e.restrictOpens P.source x) = M.circleBase j z ∧
          P.height (e.restrictOpens P.source x) = P.level}
    rw [h, image_comp, M.circleTriv_rim j z]
    rfl

end EdgeModelsTransport

section FacesTransport

attribute [local instance] diskChartsBase

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)

theorem neighbourSet_mapCarrier {E : Geometrization.GraphPresentation.BoundaryTori W₀ n} {Z : ZeroDomains W₀}
    {C : CuspCores W₀ E} (F : NeighbourFace Z C) :
    neighbourSet (Z := Z.mapCarrier e) (C := C.mapCarrier e) F = e '' neighbourSet F := by
  cases F with
  | inl F => exact image_comp e (Z.piece F.1).map F.2.1
  | inr F => exact image_comp e (C.piece F.1).map F.2.1.1

def slimEndToMap {count : ℕ} {piece : Fin count → PieceEmbedding W₀}
    (model : ∀ j, SlimModel (piece j)) (x : SlimEnd model) :
    SlimEnd (fun j => (model j).mapCarrier e) :=
  ⟨x.1, (slimModelIsInterval_mapCarrier e (m := model x.1.1)).mpr x.2⟩

section Slim

variable {E : Geometrization.GraphPresentation.BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
  (S : SlimPieces W₀ Z C)

private theorem endSet_mapCarrier (x : S.End) :
    (S.mapCarrier e).endSet (slimEndToMap e S.model x) = e '' S.endSet x := by
  unfold SlimPieces.endSet
  have h := slimModelEnd_mapCarrier e (S.model x.1.1) x.1.2
  exact (congrArg (fun s : Set (S.piece x.1.1).Piece => (e ∘ (S.piece x.1.1).map) '' s) h).trans
    (image_comp e _ _)

theorem endSet_mapCarrier_of (x : (S.mapCarrier e).End) :
    (S.mapCarrier e).endSet x = e '' S.endSet (slimEndOfMap e S.model x) :=
  endSet_mapCarrier e S (slimEndOfMap e S.model x)

def SlimPieces.residualFaceToMap : S.ResidualFace → (S.mapCarrier e).ResidualFace
  | .inl ⟨F, h⟩ => .inl ⟨F, fun x hx => h (slimEndOfMap e S.model x) hx⟩
  | .inr x => .inr ⟨slimEndToMap e S.model x.1, x.2⟩

def SlimPieces.residualFaceOfMap : (S.mapCarrier e).ResidualFace → S.ResidualFace
  | .inl ⟨F, h⟩ => .inl ⟨F, fun x hx => h (slimEndToMap e S.model x) hx⟩
  | .inr x => .inr ⟨slimEndOfMap e S.model x.1, x.2⟩

def SlimPieces.residualFaceEquiv : S.ResidualFace ≃ (S.mapCarrier e).ResidualFace where
  toFun := S.residualFaceToMap e
  invFun := S.residualFaceOfMap e
  left_inv F := by
    cases F with
    | inl F => rfl
    | inr x => rfl
  right_inv F := by
    cases F with
    | inl F => rfl
    | inr x => rfl

theorem residualSet_mapCarrier (F : S.ResidualFace) :
    (S.mapCarrier e).residualSet (S.residualFaceToMap e F) = e '' S.residualSet F := by
  cases F with
  | inl F => exact neighbourSet_mapCarrier e F.1
  | inr x => exact endSet_mapCarrier e S x.1

theorem residualFn_mapCarrier (F : S.ResidualFace) :
    (S.mapCarrier e).residualFn (S.residualFaceToMap e F) = S.residualFn F ∘ e.symm := by
  rcases F with ⟨F | F, h⟩ | x
  · rfl
  · rfl
  · rfl

theorem residualNear_mapCarrier (F : S.ResidualFace) :
    ((S.mapCarrier e).residualNear (S.residualFaceToMap e F) : Set W₁.Carrier) =
      e '' S.residualNear F := by
  rcases F with ⟨F | F, h⟩ | x
  · rfl
  · rfl
  · rfl

theorem residualOwner_mapCarrier (F : S.ResidualFace) :
    (S.mapCarrier e).residualOwner (S.residualFaceToMap e F) = S.residualOwner F := by
  rcases F with ⟨F | F, h⟩ | x
  · rfl
  · rfl
  · rfl

theorem rowSet_mapCarrier (i : S.RowIndex) :
    (S.mapCarrier e).rowSet i = e '' S.rowSet i := by
  rcases i with i | b | j
  · exact PieceEmbedding.range_mapCarrier e (Z.piece i)
  · exact PieceEmbedding.range_mapCarrier e (C.piece b)
  · exact PieceEmbedding.range_mapCarrier e (S.piece j)

theorem residualBoundary_mapCarrier :
    (S.mapCarrier e).residualBoundary = e '' S.residualBoundary := by
  rw [SlimPieces.residualBoundary, SlimPieces.residualBoundary, image_iUnion,
    ← (S.residualFaceEquiv e).surjective.iUnion_comp]
  exact iUnion_congr fun F => residualSet_mapCarrier e S F

theorem iUnion_newEnd_mapCarrier :
    (⋃ x : (S.mapCarrier e).NewEnd, (S.mapCarrier e).endSet x.1) =
      e '' ⋃ x : S.NewEnd, S.endSet x.1 := by
  rw [image_iUnion]
  have hs : Surjective fun x : S.NewEnd =>
      (⟨slimEndToMap e S.model x.1, x.2⟩ : (S.mapCarrier e).NewEnd) :=
    fun y => ⟨⟨slimEndOfMap e S.model y.1, y.2⟩, rfl⟩
  rw [← hs.iUnion_comp]
  exact iUnion_congr fun x => endSet_mapCarrier e S x.1

end Slim

section Regions

variable {E : Geometrization.GraphPresentation.BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}

private theorem CuspCores.mapCarrier_union (C : CuspCores W₀ E) :
    (⋃ b, range ((C.mapCarrier e).piece b).map) = e '' ⋃ b, range (C.piece b).map := by
  rw [image_iUnion]
  exact iUnion_congr fun b => (C.mapCarrier_range e b).1

theorem zeroCuspComplement_mapCarrier (Z : ZeroDomains W₀) (C : CuspCores W₀ E) :
    zeroCuspComplement (Z.mapCarrier e) (C.mapCarrier e) = e '' zeroCuspComplement Z C := by
  unfold zeroCuspComplement
  rw [Z.mapCarrier_union e, C.mapCarrier_union e, ← image_union]
  have hHomeo : IsHomeomorph (e : W₀.Carrier → W₁.Carrier) :=
    ⟨e.continuous, e.toHomeomorph.isOpenMap, EquivLike.bijective e⟩
  rw [← IsHomeomorph.image_interior (f := (e : W₀.Carrier → W₁.Carrier)) hHomeo _,
    image_compl_eq (EquivLike.bijective e)]

theorem slimExcisedRegion_mapCarrier (S : SlimPieces W₀ Z C) :
    slimExcisedRegion (S.mapCarrier e) = e '' slimExcisedRegion S := by
  unfold slimExcisedRegion
  rw [zeroCuspComplement_mapCarrier, S.mapCarrier_union e, relInterior_image_diffeomorph e,
    image_sdiff (EquivLike.injective e)]

theorem edgeExcisedRegion_mapCarrier (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀) :
    edgeExcisedRegion (S.mapCarrier e) (P.mapCarrier e) = e '' edgeExcisedRegion S P := by
  unfold edgeExcisedRegion
  rw [slimExcisedRegion_mapCarrier, EdgeBundle.mapCarrier_edgePiece, relInterior_image_diffeomorph e,
    image_sdiff (EquivLike.injective e)]

end Regions

theorem CircleBundle.mapCarrier_tube (R : CircleBundle W₀) (V : Set R.Base) :
    (R.mapCarrier e).tube V = e '' R.tube V :=
  e.image_restrictOpens R.domain (fun y => R.proj y ∈ V)

theorem EdgeBundle.mapCarrier_disk (P : EdgeBundle W₀) (c : P.Base) :
    (P.mapCarrier e).disk c = e '' P.disk c :=
  e.image_restrictOpens P.source (fun y => P.proj y = c ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrier_rim (P : EdgeBundle W₀) (c : P.Base) :
    (P.mapCarrier e).rim c = e '' P.rim c :=
  e.image_restrictOpens P.source (fun y => P.proj y = c ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier_vertical (P : EdgeBundle W₀) :
    (P.mapCarrier e).vertical = e '' P.vertical :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ P.cbase ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier_wholeComponent (P : EdgeBundle W₀) (C : P.EdgeBaseComponent) :
    (P.mapCarrier e).wholeComponent C = e '' P.wholeComponent C :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ C.1 ∧ P.height y ≤ P.level)

private theorem EdgeBundle.mapCarrier_wholeVertical (P : EdgeBundle W₀) (C : P.EdgeBaseComponent) :
    (P.mapCarrier e).wholeVertical C = e '' P.wholeVertical C :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ C.1 ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier_horizontalDisks (P : EdgeBundle W₀) :
    (P.mapCarrier e).horizontalDisks = e '' P.horizontalDisks := by
  rw [EdgeBundle.horizontalDisks, EdgeBundle.horizontalDisks, image_iUnion]
  exact iUnion_congr fun x => Decomposition.EdgeBundle.mapCarrier_disk e P x.1

def circleFaceLabelEquiv {E : Geometrization.GraphPresentation.BoundaryTori W₀ n} {Z : ZeroDomains W₀}
    {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀) :
    CircleFaceLabel S.ResidualFace P.EdgeBaseComponent ≃
      CircleFaceLabel (S.mapCarrier e).ResidualFace (P.mapCarrier e).EdgeBaseComponent where
  toFun := fun
    | .horizontal F => .horizontal (S.residualFaceToMap e F)
    | .vertical c => .vertical c
  invFun := fun
    | .horizontal F => .horizontal (S.residualFaceOfMap e F)
    | .vertical c => .vertical c
  left_inv f := by
    cases f with
    | horizontal F => exact congrArg CircleFaceLabel.horizontal ((S.residualFaceEquiv e).left_inv F)
    | vertical c => rfl
  right_inv f := by
    cases f with
    | horizontal F => exact congrArg CircleFaceLabel.horizontal ((S.residualFaceEquiv e).right_inv F)
    | vertical c => rfl

theorem circleFaceSet_mapCarrier {E : Geometrization.GraphPresentation.BoundaryTori W₀ n}
    {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀)
    (f : CircleFaceLabel S.ResidualFace P.EdgeBaseComponent) :
    circleFaceSet (S.mapCarrier e) (P.mapCarrier e) (circleFaceLabelEquiv e S P f) =
      e '' circleFaceSet S P f := by
  cases f with
  | horizontal F => exact residualSet_mapCarrier e S F
  | vertical c => exact EdgeBundle.mapCarrier_wholeVertical e P c

theorem allPieces_mapCarrier {E : Geometrization.GraphPresentation.BoundaryTori W₀ n}
    {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀)
    (R : CircleBundle W₀) (a : S.RowIndex ⊕ Bool) :
    allPieces (S.mapCarrier e) (P.mapCarrier e) (R.mapCarrier e) a =
      e '' allPieces S P R a := by
  rcases a with i | b
  · exact rowSet_mapCarrier e S i
  · cases b
    · exact R.mapCarrier_region e
    · exact EdgeBundle.mapCarrier_edgePiece e P

end FacesTransport

section JunctionsTransport

attribute [local instance] diskChartsBase

def Junctions.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : Geometrization.GraphPresentation.BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
    {S : SlimPieces W₀ Z C} {P : EdgeBundle W₀} {R : CircleBundle W₀}
    (J : Junctions W₀ E Z C S P R) :
    Junctions W₁ (E.mapCarrier e) (Z.mapCarrier e) (C.mapCarrier e) (S.mapCarrier e)
      (P.mapCarrier e) (R.mapCarrier e) where
  cover := by
    have h : (⋃ a, allPieces (S.mapCarrier e) (P.mapCarrier e) (R.mapCarrier e) a) =
        e '' ⋃ a, allPieces S P R a := by
      rw [image_iUnion]
      exact iUnion_congr fun a => allPieces_mapCarrier e S P R a
    rw [h, J.cover, image_univ]
    exact (EquivLike.bijective e).2.range_eq
  interiors_disjoint a a' haa' := by
    dsimp only
    have hHomeo : IsHomeomorph (e : W₀.Carrier → W₁.Carrier) :=
      ⟨e.continuous, e.toHomeomorph.isOpenMap, EquivLike.bijective e⟩
    rw [allPieces_mapCarrier e S P R a, allPieces_mapCarrier e S P R a',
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
    rw [EdgeBundle.mapCarrier_disk e P x.1, residualSet_mapCarrier]
    exact image_mono (J.horizontal_disk x)
  edge_faces F' := by
    obtain ⟨F, rfl⟩ : ∃ F, S.residualFaceToMap e F = F' :=
      ⟨S.residualFaceOfMap e F', (S.residualFaceEquiv e).right_inv F'⟩
    have h1 : (⋃ (x : (P.mapCarrier e).EdgeEnd)
        (_ : S.residualFaceToMap e (J.horizontal x) = S.residualFaceToMap e F),
          (P.mapCarrier e).disk x.1) =
        e '' ⋃ (x : P.EdgeEnd) (_ : J.horizontal x = F), P.disk x.1 := by
      rw [image_iUnion]
      refine iUnion_congr fun x => ?_
      rw [image_iUnion]
      exact iUnion_congr_Prop (S.residualFaceEquiv e).apply_eq_iff_eq fun _ =>
        EdgeBundle.mapCarrier_disk e P x.1
    rw [h1, EdgeBundle.mapCarrier_edgePiece, residualSet_mapCarrier,
      ← image_inter (EquivLike.injective e), J.edge_faces F]
  rimBase := J.rimBase
  rimBase_smooth := J.rimBase_smooth
  rim_fibre c hc :=
    (EdgeBundle.mapCarrier_rim e P c).trans
      ((congrArg (fun s => e '' s) (J.rim_fibre c hc)).trans
        (CircleBundle.mapCarrier_fibre e R (J.rimBase c)).symm)
  edge_region := by
    rw [EdgeBundle.mapCarrier_edgePiece, CircleBundle.mapCarrier_region,
      ← image_inter (EquivLike.injective e), J.edge_region,
      EdgeBundle.mapCarrier_vertical]
  local_faces c hc := by
    obtain ⟨U, hcU, L, φ, hL1, hL2, hφ, hsurj, hcb⟩ := J.local_faces c hc
    refine ⟨U, hcU, L.map (circleFaceLabelEquiv e S P).toEmbedding,
      fun f' => φ ((circleFaceLabelEquiv e S P).symm f'), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_map]
      exact hL1
    · rw [Finset.card_map]
      exact hL2
    · intro f' hf'
      obtain ⟨f, rfl⟩ := (circleFaceLabelEquiv e S P).surjective f'
      have hf : f ∈ L := (Finset.mem_map' _).mp hf'
      obtain ⟨h1, h2, h3⟩ := hφ f hf
      simp only [Equiv.symm_apply_apply]
      refine ⟨h1, h2, h3.trans ?_⟩
      ext c'
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [CircleBundle.mapCarrier_fibre, circleFaceSet_mapCarrier,
        image_subset_image_iff (EquivLike.injective e)]
    · intro v
      obtain ⟨w, hw⟩ := hsurj fun f => v ⟨circleFaceLabelEquiv e S P f.1,
        Finset.mem_map_of_mem (circleFaceLabelEquiv e S P).toEmbedding f.2⟩
      refine ⟨w, ?_⟩
      funext f'
      have hf'' := congrFun hw ⟨(circleFaceLabelEquiv e S P).symm f'.1,
        Finset.mem_map_equiv.mp f'.2⟩
      exact hf''.trans (congrArg v (Subtype.ext ((circleFaceLabelEquiv e S P).apply_symm_apply f'.1)))
    · refine hcb.trans ?_
      ext c'
      refine and_congr_right fun _ => ⟨fun h f' hf' => h _ (Finset.mem_map_equiv.mp hf'),
        fun h f hf => ?_⟩
      have := h (circleFaceLabelEquiv e S P f)
        (Finset.mem_map_of_mem (circleFaceLabelEquiv e S P).toEmbedding hf)
      simpa using this
  region_eq := by
    rw [edgeExcisedRegion_mapCarrier e S P, J.region_eq, CircleBundle.mapCarrier_region]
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

def LabelledCornerTubes.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : Geometrization.GraphPresentation.BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
    {S : SlimPieces W₀ Z C} {P : EdgeBundle W₀} {R : CircleBundle W₀}
    {J : Junctions W₀ E Z C S P R} (T : LabelledCornerTubes J) :
    LabelledCornerTubes (J.mapCarrier e) where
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
      (EdgeBundle.mapCarrier_wholeComponent e P (show P.EdgeEnd from x).component))).trans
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

end JunctionsTransport

section RowsTransport

attribute [local instance] diskChartsBase diskChartsEdges

def Rows.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : Geometrization.GraphPresentation.BoundaryTori W₀ n} (Rw : Rows W₀ E) : Rows W₁ (E.mapCarrier e) where
  zero := Rw.zero.mapCarrier e
  cusp := Rw.cusp.mapCarrier e
  slim := Rw.slim.mapCarrier e
  edge := Rw.edge.mapCarrier e
  edgeModels := Rw.edgeModels.mapCarrier e
  circle := Rw.circle.mapCarrier e
  junctions := Rw.junctions.mapCarrier e
  labelledTubes := Rw.labelledTubes.mapCarrier e

end RowsTransport

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
