import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportEdge74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportSlim74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

attribute [local instance] diskChartsBase_FC39P0

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}
  (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)

theorem neighbourSet_mapCarrier74 {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀}
    {C : CuspCores W₀ E} (F : NeighbourFace Z C) :
    neighbourSet (Z := Z.mapCarrier74 e) (C := C.mapCarrier74 e) F = e '' neighbourSet F := by
  cases F with
  | inl F => exact image_comp e (Z.piece F.1).map F.2.1
  | inr F => exact image_comp e (C.piece F.1).map F.2.1.1

def slimEndToMap74 {count : ℕ} {piece : Fin count → PieceEmbedding W₀}
    (model : ∀ j, SlimModel (piece j)) (x : SlimEnd model) :
    SlimEnd (fun j => (model j).mapCarrier74 e) :=
  ⟨x.1, (slimModelIsInterval_mapCarrier74 e (m := model x.1.1)).mpr x.2⟩

theorem slimEndOfMap74_toMap {count : ℕ} {piece : Fin count → PieceEmbedding W₀}
    (model : ∀ j, SlimModel (piece j)) (x : SlimEnd model) :
    slimEndOfMap74 e model (slimEndToMap74 e model x) = x :=
  rfl

theorem slimEndToMap74_ofMap {count : ℕ} {piece : Fin count → PieceEmbedding W₀}
    (model : ∀ j, SlimModel (piece j)) (x : SlimEnd (fun j => (model j).mapCarrier74 e)) :
    slimEndToMap74 e model (slimEndOfMap74 e model x) = x :=
  rfl

section Slim

variable {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
  (S : SlimPiecesV2 W₀ Z C)

theorem endSet_mapCarrier74 (x : S.End) :
    (S.mapCarrier74 e).endSet (slimEndToMap74 e S.model x) = e '' S.endSet x := by
  unfold SlimPiecesV2.endSet
  have h := slimModelEnd_mapCarrier74 e (S.model x.1.1) x.1.2
  exact (congrArg (fun s : Set (S.piece x.1.1).Piece => (e ∘ (S.piece x.1.1).map) '' s) h).trans
    (image_comp e _ _)

theorem endSet_mapCarrier74_of (x : (S.mapCarrier74 e).End) :
    (S.mapCarrier74 e).endSet x = e '' S.endSet (slimEndOfMap74 e S.model x) :=
  endSet_mapCarrier74 e S (slimEndOfMap74 e S.model x)

def SlimPiecesV2.resToMap74 : S.ResidualFace → (S.mapCarrier74 e).ResidualFace
  | .inl ⟨F, h⟩ => .inl ⟨F, fun x hx => h (slimEndOfMap74 e S.model x) hx⟩
  | .inr x => .inr ⟨slimEndToMap74 e S.model x.1, x.2⟩

def SlimPiecesV2.resOfMap74 : (S.mapCarrier74 e).ResidualFace → S.ResidualFace
  | .inl ⟨F, h⟩ => .inl ⟨F, fun x hx => h (slimEndToMap74 e S.model x) hx⟩
  | .inr x => .inr ⟨slimEndOfMap74 e S.model x.1, x.2⟩

def SlimPiecesV2.residualEquiv74 : S.ResidualFace ≃ (S.mapCarrier74 e).ResidualFace where
  toFun := S.resToMap74 e
  invFun := S.resOfMap74 e
  left_inv F := by
    cases F with
    | inl F => rfl
    | inr x => rfl
  right_inv F := by
    cases F with
    | inl F => rfl
    | inr x => rfl

theorem residualSet_mapCarrier74 (F : S.ResidualFace) :
    (S.mapCarrier74 e).residualSet (S.resToMap74 e F) = e '' S.residualSet F := by
  cases F with
  | inl F => exact neighbourSet_mapCarrier74 e F.1
  | inr x => exact endSet_mapCarrier74 e S x.1

theorem residualFn_mapCarrier74 (F : S.ResidualFace) :
    (S.mapCarrier74 e).residualFn (S.resToMap74 e F) = S.residualFn F ∘ e.symm := by
  rcases F with ⟨F | F, h⟩ | x
  · rfl
  · rfl
  · rfl

theorem residualNear_mapCarrier74 (F : S.ResidualFace) :
    ((S.mapCarrier74 e).residualNear (S.resToMap74 e F) : Set W₁.Carrier) =
      e '' S.residualNear F := by
  rcases F with ⟨F | F, h⟩ | x
  · rfl
  · rfl
  · rfl

theorem residualOwner_mapCarrier74 (F : S.ResidualFace) :
    (S.mapCarrier74 e).residualOwner (S.resToMap74 e F) = S.residualOwner F := by
  rcases F with ⟨F | F, h⟩ | x
  · rfl
  · rfl
  · rfl

theorem rowSet_mapCarrier74 (i : S.RowIndex) :
    (S.mapCarrier74 e).rowSet i = e '' S.rowSet i := by
  rcases i with i | b | j
  · exact PieceEmbedding.range_mapCarrier74 e (Z.piece i)
  · exact PieceEmbedding.range_mapCarrier74 e (C.piece b)
  · exact PieceEmbedding.range_mapCarrier74 e (S.piece j)

theorem boundaryM2_mapCarrier74 :
    (S.mapCarrier74 e).boundaryM2 = e '' S.boundaryM2 := by
  rw [SlimPiecesV2.boundaryM2, SlimPiecesV2.boundaryM2, image_iUnion,
    ← (S.residualEquiv74 e).surjective.iUnion_comp]
  exact iUnion_congr fun F => residualSet_mapCarrier74 e S F

theorem iUnion_newEnd_mapCarrier74 :
    (⋃ x : (S.mapCarrier74 e).NewEnd, (S.mapCarrier74 e).endSet x.1) =
      e '' ⋃ x : S.NewEnd, S.endSet x.1 := by
  rw [image_iUnion]
  have hs : Surjective fun x : S.NewEnd =>
      (⟨slimEndToMap74 e S.model x.1, x.2⟩ : (S.mapCarrier74 e).NewEnd) :=
    fun y => ⟨⟨slimEndOfMap74 e S.model y.1, y.2⟩, rfl⟩
  rw [← hs.iUnion_comp]
  exact iUnion_congr fun x => endSet_mapCarrier74 e S x.1

end Slim

theorem mem_image_iff_symm_R74 {e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier}
    {A : Set W₀.Carrier} {y : W₁.Carrier} : y ∈ e '' A ↔ e.symm y ∈ A :=
  ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, e.symm_apply_apply]; exact hx,
    fun h => ⟨e.symm y, h, e.apply_symm_apply y⟩⟩

section Regions

variable {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}

theorem CuspCores.mapCarrier74_union (C : CuspCores W₀ E) :
    (⋃ b, range ((C.mapCarrier74 e).piece b).map) = e '' ⋃ b, range (C.piece b).map := by
  rw [image_iUnion]
  exact iUnion_congr fun b => (C.mapCarrier74_range e b).1

theorem carrier_bijective_R74 : Bijective (e : W₀.Carrier → W₁.Carrier) :=
  e.toEquiv.bijective

theorem carrier_injective_R74 : Injective (e : W₀.Carrier → W₁.Carrier) :=
  e.toEquiv.injective

theorem regionM1_mapCarrier74 (Z : ZeroDomains W₀) (C : CuspCores W₀ E) :
    regionM1 (Z.mapCarrier74 e) (C.mapCarrier74 e) = e '' regionM1 Z C := by
  unfold regionM1
  rw [Z.mapCarrier74_union e, C.mapCarrier74_union e, ← image_union, ← image_interior_R74 e,
    image_compl_eq (carrier_bijective_R74 e)]

theorem regionM2_mapCarrier74 (S : SlimPiecesV2 W₀ Z C) :
    regionM2 (S.mapCarrier74 e) = e '' regionM2 S := by
  unfold regionM2
  rw [regionM1_mapCarrier74, S.mapCarrier74_union e, relInt_image_R74,
    image_sdiff (carrier_injective_R74 e)]

theorem regionM3_mapCarrier74 (hk : W₀.kind = W₁.kind) (S : SlimPiecesV2 W₀ Z C)
    (P : EdgeBundle W₀) :
    regionM3 (S.mapCarrier74 e) (P.mapCarrier74 e hk) = e '' regionM3 S P := by
  unfold regionM3
  rw [regionM2_mapCarrier74, EdgeBundle.mapCarrier74_edgePiece, relInt_image_R74,
    image_sdiff (carrier_injective_R74 e)]

end Regions

theorem CircleBundle.mapCarrier74_tube (R : CircleBundle W₀) (V : Set R.Base) :
    (R.mapCarrier74 e).tube V = e '' R.tube V :=
  e.image_restrictOpens74 R.domain (fun y => R.proj y ∈ V)

theorem EdgeBundle.mapCarrier74_disk (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) (c : P.Base) :
    (P.mapCarrier74 e hk).disk c = e '' P.disk c :=
  e.image_restrictOpens74 P.source (fun y => P.proj y = c ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrier74_rim (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) (c : P.Base) :
    (P.mapCarrier74 e hk).rim c = e '' P.rim c :=
  e.image_restrictOpens74 P.source (fun y => P.proj y = c ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier74_vertical (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) :
    (P.mapCarrier74 e hk).vertical = e '' P.vertical :=
  e.image_restrictOpens74 P.source (fun y => P.proj y ∈ P.cbase ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier74_wholeComponent (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀)
    (C : P.EdgeBaseComponent) :
    (P.mapCarrier74 e hk).wholeComponent C = e '' P.wholeComponent C :=
  e.image_restrictOpens74 P.source (fun y => P.proj y ∈ C.1 ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrier74_wholeVertical (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀)
    (C : P.EdgeBaseComponent) :
    (P.mapCarrier74 e hk).wholeVertical C = e '' P.wholeVertical C :=
  e.image_restrictOpens74 P.source (fun y => P.proj y ∈ C.1 ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrier74_horizontalDisks (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) :
    (P.mapCarrier74 e hk).horizontalDisks = e '' P.horizontalDisks := by
  rw [EdgeBundle.horizontalDisks, EdgeBundle.horizontalDisks, image_iUnion]
  exact iUnion_congr fun x => EdgeBundle.mapCarrier74_disk e hk P x.1

def labelEquiv74 (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀}
    {C : CuspCores W₀ E} (S : SlimPiecesV2 W₀ Z C) (P : EdgeBundle W₀) :
    CircleFaceLabel S.ResidualFace P.EdgeBaseComponent ≃
      CircleFaceLabel (S.mapCarrier74 e).ResidualFace (P.mapCarrier74 e hk).EdgeBaseComponent where
  toFun := fun
    | .horizontal F => .horizontal (S.resToMap74 e F)
    | .vertical c => .vertical c
  invFun := fun
    | .horizontal F => .horizontal (S.resOfMap74 e F)
    | .vertical c => .vertical c
  left_inv f := by
    cases f with
    | horizontal F => exact congrArg CircleFaceLabel.horizontal ((S.residualEquiv74 e).left_inv F)
    | vertical c => rfl
  right_inv f := by
    cases f with
    | horizontal F => exact congrArg CircleFaceLabel.horizontal ((S.residualEquiv74 e).right_inv F)
    | vertical c => rfl

theorem circleFaceSet_mapCarrier74 (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n}
    {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPiecesV2 W₀ Z C) (P : EdgeBundle W₀)
    (f : CircleFaceLabel S.ResidualFace P.EdgeBaseComponent) :
    circleFaceSet (S.mapCarrier74 e) (P.mapCarrier74 e hk) (labelEquiv74 e hk S P f) =
      e '' circleFaceSet S P f := by
  cases f with
  | horizontal F => exact residualSet_mapCarrier74 e S F
  | vertical c => exact EdgeBundle.mapCarrier74_wholeVertical e hk P c

theorem allPieces_mapCarrier74 (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n}
    {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPiecesV2 W₀ Z C) (P : EdgeBundle W₀)
    (R : CircleBundle W₀) (a : S.RowIndex ⊕ Bool) :
    allPieces (S.mapCarrier74 e) (P.mapCarrier74 e hk) (R.mapCarrier74 e) a =
      e '' allPieces S P R a := by
  rcases a with i | b
  · exact rowSet_mapCarrier74 e S i
  · cases b
    · exact R.mapCarrier74_region e
    · exact EdgeBundle.mapCarrier74_edgePiece e hk P

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
