module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportEdge
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportSlim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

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
  (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)

theorem neighbourSet_mapCarrier {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀}
    {C : CuspCores W₀ E} (F : NeighbourFace Z C) :
    neighbourSet (Z := Z.mapCarrier e) (C := C.mapCarrier e) F = e '' neighbourSet F := by
  cases F with
  | inl F => exact image_comp e (Z.piece F.1).map F.2.1
  | inr F => exact image_comp e (C.piece F.1).map F.2.1.1

def slimEndToMap {count : ℕ} {piece : Fin count → PieceEmbedding W₀}
    (model : ∀ j, SlimModel (piece j)) (x : SlimEnd model) :
    SlimEnd (fun j => (model j).mapCarrier e) :=
  ⟨x.1, (slimModelIsInterval_mapCarrier e (m := model x.1.1)).mpr x.2⟩

theorem slimEndOfMap_toMap {count : ℕ} {piece : Fin count → PieceEmbedding W₀}
    (model : ∀ j, SlimModel (piece j)) (x : SlimEnd model) :
    slimEndOfMap e model (slimEndToMap e model x) = x :=
  rfl

theorem slimEndToMap_ofMap {count : ℕ} {piece : Fin count → PieceEmbedding W₀}
    (model : ∀ j, SlimModel (piece j)) (x : SlimEnd (fun j => (model j).mapCarrier e)) :
    slimEndToMap e model (slimEndOfMap e model x) = x :=
  rfl

section Slim

variable {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
  (S : SlimPieces W₀ Z C)

theorem endSet_mapCarrier (x : S.End) :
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

theorem boundaryM2_mapCarrier74 :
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

theorem mem_image_iff_symm {e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier}
    {A : Set W₀.Carrier} {y : W₁.Carrier} : y ∈ e '' A ↔ e.symm y ∈ A :=
  ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, e.symm_apply_apply]; exact hx,
    fun h => ⟨e.symm y, h, e.apply_symm_apply y⟩⟩

section Regions

variable {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}

theorem CuspCores.mapCarrier_union (C : CuspCores W₀ E) :
    (⋃ b, range ((C.mapCarrier e).piece b).map) = e '' ⋃ b, range (C.piece b).map := by
  rw [image_iUnion]
  exact iUnion_congr fun b => (C.mapCarrier_range e b).1

theorem carrier_bijective : Bijective (e : W₀.Carrier → W₁.Carrier) :=
  e.toEquiv.bijective

theorem carrier_injective : Injective (e : W₀.Carrier → W₁.Carrier) :=
  e.toEquiv.injective

theorem regionM1_mapCarrier74 (Z : ZeroDomains W₀) (C : CuspCores W₀ E) :
    zeroCuspComplement (Z.mapCarrier e) (C.mapCarrier e) = e '' zeroCuspComplement Z C := by
  unfold zeroCuspComplement
  rw [Z.mapCarrier_union e, C.mapCarrier_union e, ← image_union, ← image_interior e,
    image_compl_eq (carrier_bijective e)]

theorem regionM2_mapCarrier74 (S : SlimPieces W₀ Z C) :
    slimExcisedRegion (S.mapCarrier e) = e '' slimExcisedRegion S := by
  unfold slimExcisedRegion
  rw [regionM1_mapCarrier74, S.mapCarrier_union e, relInt_image,
    image_sdiff (carrier_injective e)]

theorem regionM3_mapCarrier74 (hk : W₀.kind = W₁.kind) (S : SlimPieces W₀ Z C)
    (P : EdgeBundle W₀) :
    edgeExcisedRegion (S.mapCarrier e) (P.mapCarrier e hk) = e '' edgeExcisedRegion S P := by
  unfold edgeExcisedRegion
  rw [regionM2_mapCarrier74, EdgeBundle.mapCarrier_edgePiece, relInt_image,
    image_sdiff (carrier_injective e)]

end Regions

theorem CircleBundle.mapCarrier_tube (R : CircleBundle W₀) (V : Set R.Base) :
    (R.mapCarrier e).tube V = e '' R.tube V :=
  e.image_restrictOpens R.domain (fun y => R.proj y ∈ V)

theorem EdgeBundle.mapCarrier_disk (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) (c : P.Base) :
    (P.mapCarrier e hk).disk c = e '' P.disk c :=
  e.image_restrictOpens P.source (fun y => P.proj y = c ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrier_rim (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) (c : P.Base) :
    (P.mapCarrier e hk).rim c = e '' P.rim c :=
  e.image_restrictOpens P.source (fun y => P.proj y = c ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier_vertical (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) :
    (P.mapCarrier e hk).vertical = e '' P.vertical :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ P.cbase ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier_wholeComponent (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀)
    (C : P.EdgeBaseComponent) :
    (P.mapCarrier e hk).wholeComponent C = e '' P.wholeComponent C :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ C.1 ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrier_wholeVertical (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀)
    (C : P.EdgeBaseComponent) :
    (P.mapCarrier e hk).wholeVertical C = e '' P.wholeVertical C :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ C.1 ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier_horizontalDisks (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) :
    (P.mapCarrier e hk).horizontalDisks = e '' P.horizontalDisks := by
  rw [EdgeBundle.horizontalDisks, EdgeBundle.horizontalDisks, image_iUnion]
  exact iUnion_congr fun x => Decomposition.EdgeBundle.mapCarrier_disk e hk P x.1

def circleFaceLabelEquiv (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀}
    {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀) :
    CircleFaceLabel S.ResidualFace P.EdgeBaseComponent ≃
      CircleFaceLabel (S.mapCarrier e).ResidualFace (P.mapCarrier e hk).EdgeBaseComponent where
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

theorem circleFaceSet_mapCarrier (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n}
    {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀)
    (f : CircleFaceLabel S.ResidualFace P.EdgeBaseComponent) :
    circleFaceSet (S.mapCarrier e) (P.mapCarrier e hk) (circleFaceLabelEquiv e hk S P f) =
      e '' circleFaceSet S P f := by
  cases f with
  | horizontal F => exact residualSet_mapCarrier e S F
  | vertical c => exact EdgeBundle.mapCarrier_wholeVertical e hk P c

theorem allPieces_mapCarrier (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n}
    {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀)
    (R : CircleBundle W₀) (a : S.RowIndex ⊕ Bool) :
    allPieces (S.mapCarrier e) (P.mapCarrier e hk) (R.mapCarrier e) a =
      e '' allPieces S P R a := by
  rcases a with i | b
  · exact rowSet_mapCarrier e S i
  · cases b
    · exact R.mapCarrier_region e
    · exact EdgeBundle.mapCarrier_edgePiece e hk P

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
