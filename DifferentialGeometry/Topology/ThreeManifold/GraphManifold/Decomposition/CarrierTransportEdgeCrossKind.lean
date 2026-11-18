module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierCrossKind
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

def EdgeBundle.mapCarrierCrossKind (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (P : EdgeBundle W₀) : EdgeBundle W₁ where
  Base := P.Base
  source := e.imageOpens P.source
  source_interior := by
    exact (image_mono P.source_interior).trans (le_of_eq
      (show e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) from
        e.image_interior (by simp)))
  proj := P.proj.comp ⟨e.restrictOpens P.source, (e.restrictOpens P.source).continuous⟩
  proj_smooth := P.proj_smooth.comp (e.restrictOpens P.source).contMDiff
  proj_submersion x := by
    have hp : MDifferentiableAt W₀.model (𝓡 1) P.proj (e.restrictOpens P.source x) :=
      (P.proj_smooth _).mdifferentiableAt (by simp)
    have hr : MDifferentiableAt W₁.model W₀.model (e.restrictOpens P.source) x :=
      (e.restrictOpens P.source).mdifferentiable (by simp) x
    change Surjective (mfderiv W₁.model (𝓡 1) (P.proj ∘ e.restrictOpens P.source) x)
    rw [mfderiv_comp x hp hr]
    exact (P.proj_submersion _).comp (mfderiv_diffeo_bijective _ x).2
  height := P.height ∘ e.restrictOpens P.source
  height_smooth := P.height_smooth.comp (e.restrictOpens P.source).contMDiff
  level := P.level
  rank_two x hx := by
    have hp : MDifferentiableAt W₀.model (𝓡 1) P.proj (e.restrictOpens P.source x) :=
      (P.proj_smooth _).mdifferentiableAt (by simp)
    have hh : MDifferentiableAt W₀.model 𝓘(ℝ, ℝ) P.height (e.restrictOpens P.source x) :=
      (P.height_smooth _).mdifferentiableAt (by simp)
    have hr : MDifferentiableAt W₁.model W₀.model (e.restrictOpens P.source) x :=
      (e.restrictOpens P.source).mdifferentiable (by simp) x
    have e1 := mfderiv_comp x hp hr
    have e2 := mfderiv_comp x hh hr
    intro ab
    obtain ⟨w, hw⟩ := P.rank_two (e.restrictOpens P.source x) hx ab
    obtain ⟨v, rfl⟩ := (mfderiv_diffeo_bijective (e.restrictOpens P.source) x).2 w
    refine ⟨v, ?_⟩
    change (mfderiv W₁.model (𝓡 1) (P.proj ∘ e.restrictOpens P.source) x v,
      mfderiv W₁.model 𝓘(ℝ, ℝ) (P.height ∘ e.restrictOpens P.source) x v) = ab
    rw [e1, e2]
    exact hw
  proper K hK := by
    have h := e.image_restrictOpens P.source (fun y => P.proj y ∈ K ∧ P.height y ≤ P.level)
    change IsCompact (Subtype.val '' {x : e.imageOpens P.source |
      P.proj (e.restrictOpens P.source x) ∈ K ∧
        P.height (e.restrictOpens P.source x) ≤ P.level})
    rw [h]
    exact (P.proper K hK).image e.continuous
  fibre_disk c := by
    obtain ⟨φ, hφ, hr⟩ := P.fibre_disk c
    refine ⟨e ∘ φ, isSmoothEmbedding_comp_carrier_cross_disk e hφ, ?_⟩
    have h := e.image_restrictOpens P.source (fun y => P.proj y = c ∧ P.height y ≤ P.level)
    change range (e ∘ φ) = Subtype.val '' {x : e.imageOpens P.source |
      P.proj (e.restrictOpens P.source x) = c ∧
        P.height (e.restrictOpens P.source x) ≤ P.level}
    rw [h, range_comp, hr]
  cbase := P.cbase
  cbase_compact := P.cbase_compact
  cbase_domain := P.cbase_domain

theorem EdgeBundle.mapCarrierCrossKind_edgePiece (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (P : EdgeBundle W₀) :
    (P.mapCarrierCrossKind e).edgePiece = e '' P.edgePiece :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ P.cbase ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrierCrossKind_height (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (P : EdgeBundle W₀) (x : (P.mapCarrierCrossKind e).source) :
    (P.mapCarrierCrossKind e).height x = P.height (e.restrictOpens P.source x) ∧
      (P.mapCarrierCrossKind e).proj x = P.proj (e.restrictOpens P.source x) :=
  ⟨rfl, rfl⟩

section Faces

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)

section Regions

variable {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}

theorem edgeExcisedRegion_mapCarrierCrossKind (S : SlimPieces W₀ Z C)
    (P : EdgeBundle W₀) :
    edgeExcisedRegion (S.mapCarrier e) (P.mapCarrierCrossKind e) = e '' edgeExcisedRegion S P := by
  unfold edgeExcisedRegion
  rw [slimExcisedRegion_mapCarrier, EdgeBundle.mapCarrierCrossKind_edgePiece, relInterior_image_diffeomorph e,
    image_sdiff (EquivLike.injective e)]

end Regions

theorem EdgeBundle.mapCarrierCrossKind_disk (P : EdgeBundle W₀) (c : P.Base) :
    (P.mapCarrierCrossKind e).disk c = e '' P.disk c :=
  e.image_restrictOpens P.source (fun y => P.proj y = c ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrierCrossKind_rim (P : EdgeBundle W₀) (c : P.Base) :
    (P.mapCarrierCrossKind e).rim c = e '' P.rim c :=
  e.image_restrictOpens P.source (fun y => P.proj y = c ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrierCrossKind_vertical (P : EdgeBundle W₀) :
    (P.mapCarrierCrossKind e).vertical = e '' P.vertical :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ P.cbase ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrierCrossKind_wholeComponent (P : EdgeBundle W₀)
    (C : P.EdgeBaseComponent) :
    (P.mapCarrierCrossKind e).wholeComponent C = e '' P.wholeComponent C :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ C.1 ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrierCrossKind_wholeVertical (P : EdgeBundle W₀)
    (C : P.EdgeBaseComponent) :
    (P.mapCarrierCrossKind e).wholeVertical C = e '' P.wholeVertical C :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ C.1 ∧ P.height y = P.level)

theorem EdgeBundle.mapCarrierCrossKind_horizontalDisks (P : EdgeBundle W₀) :
    (P.mapCarrierCrossKind e).horizontalDisks = e '' P.horizontalDisks := by
  rw [EdgeBundle.horizontalDisks, EdgeBundle.horizontalDisks, image_iUnion]
  exact iUnion_congr fun x => Decomposition.EdgeBundle.mapCarrierCrossKind_disk e P x.1

def labelEquivCrossKind {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀}
    {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀) :
    CircleFaceLabel S.ResidualFace P.EdgeBaseComponent ≃
      CircleFaceLabel (S.mapCarrier e).ResidualFace
        (P.mapCarrierCrossKind e).EdgeBaseComponent where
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

theorem circleFaceSet_mapCarrierCrossKind {E : BoundaryTori W₀ n}
    {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀)
    (f : CircleFaceLabel S.ResidualFace P.EdgeBaseComponent) :
    circleFaceSet (S.mapCarrier e) (P.mapCarrierCrossKind e) (labelEquivCrossKind e S P f) =
      e '' circleFaceSet S P f := by
  cases f with
  | horizontal F => exact residualSet_mapCarrier e S F
  | vertical c => exact EdgeBundle.mapCarrierCrossKind_wholeVertical e P c

theorem allPieces_mapCarrierCrossKind {E : BoundaryTori W₀ n}
    {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) (P : EdgeBundle W₀)
    (R : CircleBundle W₀) (a : S.RowIndex ⊕ Bool) :
    allPieces (S.mapCarrier e) (P.mapCarrierCrossKind e) (R.mapCarrier e) a =
      e '' allPieces S P R a := by
  rcases a with i | b
  · exact rowSet_mapCarrier e S i
  · cases b
    · exact R.mapCarrier_region e
    · exact EdgeBundle.mapCarrierCrossKind_edgePiece e P

end Faces

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
