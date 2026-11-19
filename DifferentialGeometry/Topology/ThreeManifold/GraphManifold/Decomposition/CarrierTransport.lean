module

public import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCertRestrict
public import DifferentialGeometry.Analysis.Calculus.Manifold.DiffeomorphPullback
public import DifferentialGeometry.Geometry.Manifold.Diffeomorphism
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleRestriction
public import DifferentialGeometry.Topology.RelativeInterior
public import DifferentialGeometry.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportPorts

@[expose] public section

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Generic

variable {EN HN EN' HN' : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [TopologicalSpace HN']
  {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'} {N N' : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace N'] [ChartedSpace HN' N']

def _root_.Diffeomorph.imageOpens (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N) : Opens N' :=
  ⟨Φ '' U, Φ.toHomeomorph.isOpenMap _ U.isOpen⟩

def _root_.Diffeomorph.restrictOpens (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N) :
    Φ.imageOpens U ≃ₘ⟮I', I⟯ U where
  toFun y := ⟨Φ.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, Φ.symm_apply_apply]
    exact hx⟩
  invFun x := ⟨Φ x.1, ⟨x.1, x.2, rfl⟩⟩
  left_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  right_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).mp
    (Φ.symm.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (Φ.imageOpens U) _).mp
    (Φ.contMDiff.comp contMDiff_subtype_val)

def _root_.Diffeomorph.restrictPreimage (Φ : N ≃ₘ⟮I, I'⟯ N') (V : Opens N') :
    Opens.comap ⟨Φ, Φ.continuous⟩ V ≃ₘ⟮I, I'⟯ V where
  toFun x := ⟨Φ x.1, x.2⟩
  invFun y := ⟨Φ.symm y.1, by
    change Φ (Φ.symm y.1) ∈ V
    rw [Φ.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V _).mp
    (Φ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (Opens.comap ⟨Φ, Φ.continuous⟩ V) _).mp
    (Φ.symm.contMDiff.comp contMDiff_subtype_val)

theorem _root_.Diffeomorph.image_restrictOpens (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N)
    (Q : U → Prop) :
    Subtype.val '' {x : Φ.imageOpens U | Q (Φ.restrictOpens U x)} =
      Φ '' (Subtype.val '' {y : U | Q y}) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ.restrictOpens U x, ⟨_, hx, rfl⟩, Φ.apply_symm_apply x.1⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(Φ.restrictOpens U).symm y, ?_, rfl⟩
    change Q (Φ.restrictOpens U ((Φ.restrictOpens U).symm y))
    rw [Diffeomorph.apply_symm_apply]
    exact hy

theorem _root_.Diffeomorph.image_setOf {α : Type*} (Φ : N ≃ₘ⟮I, I'⟯ N') (S : Set N) (f : N → α)
    (Q : α → Prop) :
    {x | x ∈ Φ '' S ∧ Q ((f ∘ Φ.symm) x)} = Φ '' {y | y ∈ S ∧ Q (f y)} := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hq⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    change Q (f (Φ.symm (Φ y))) at hq
    rwa [Φ.symm_apply_apply] at hq
  · rintro ⟨y, ⟨hy, hq⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    change Q (f (Φ.symm (Φ y)))
    rwa [Φ.symm_apply_apply]

end Generic

variable {W₀ W₁ : CompactCarrier.{u}}

def PieceEmbedding.ofComp {W : CompactCarrier.{u}} {EN HN : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {I : ModelWithCorners ℝ EN HN} {N : Type*}
    [TopologicalSpace N] [ChartedSpace HN N] (Q : Type u) [TopologicalSpace Q]
    [ChartedSpace (EuclideanHalfSpace 3) Q] [IsManifold (𝓡∂ 3) ∞ Q] [CompactSpace Q] [T2Space Q]
    [SecondCountableTopology Q] [ConnectedSpace Q] (j : Q → N) (hj : ContMDiff (𝓡∂ 3) I ∞ j)
    (hjb : ∀ q, Bijective (mfderiv (𝓡∂ 3) I j q)) (hji : Injective j)
    (e : N ≃ₘ⟮I, W.model⟯ W.Carrier) : PieceEmbedding W where
  Piece := Q
  map := e ∘ j
  smooth := e.contMDiff.comp hj
  mfderiv_bijective q := by
    have hd : MDifferentiableAt (𝓡∂ 3) I j q := (hj q).mdifferentiableAt (by simp)
    have he : MDifferentiableAt I W.model e (j q) := e.mdifferentiable (by simp) _
    rw [mfderiv_comp q he hd]
    exact (Diffeomorph.isInvertible_mfderiv (x := j q) e (by simp)).bijective.comp (hjb q)
  injective := e.injective.comp hji

theorem PieceEmbedding.ofComp_range {W : CompactCarrier.{u}} {EN HN : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    (Q : Type u) [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q]
    [IsManifold (𝓡∂ 3) ∞ Q] [CompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [ConnectedSpace Q] (j : Q → N) (hj : ContMDiff (𝓡∂ 3) I ∞ j)
    (hjb : ∀ q, Bijective (mfderiv (𝓡∂ 3) I j q)) (hji : Injective j)
    (e : N ≃ₘ⟮I, W.model⟯ W.Carrier) :
    range (GraphManifold.PieceEmbedding.ofComp Q j hj hjb hji e).map = e '' range j ∧
      Decomposition.pieceBoundary (GraphManifold.PieceEmbedding.ofComp Q j hj hjb hji e) =
        e '' (j '' (𝓡∂ 3).boundary Q) :=
  ⟨range_comp e j, image_comp e j _⟩

def PieceEmbedding.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (P : PieceEmbedding W₀) : PieceEmbedding W₁ :=
  P.ofMap (e ∘ P.map) (e.contMDiff.comp P.smooth)
    (fun q => by
      have hd : MDifferentiableAt (𝓡∂ 3) W₀.model P.map q := P.mdifferentiable_map q
      have he : MDifferentiableAt W₀.model W₁.model e (P.map q) := e.mdifferentiable (by simp) _
      rw [mfderiv_comp q he hd]
      exact (Diffeomorph.isInvertible_mfderiv (x := P.map q) e (by simp)).bijective.comp (P.mfderiv_bijective q))
    (e.injective.comp P.injective)

section Primitive

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)

theorem PieceEmbedding.mapCarrier_map (P : PieceEmbedding W₀) :
    (P.mapCarrier e).map = e ∘ P.map :=
  rfl

theorem PieceEmbedding.range_mapCarrier (P : PieceEmbedding W₀) :
    range (P.mapCarrier e).map = e '' range P.map :=
  range_comp e P.map

theorem PieceEmbedding.pieceBoundary_mapCarrier (P : PieceEmbedding W₀) :
    Decomposition.pieceBoundary (P.mapCarrier e) = e '' Decomposition.pieceBoundary P :=
  image_comp e P.map _

end Primitive

section Disk

attribute [local instance] diskCharts diskSmooth

theorem isSmoothEmbedding_comp_carrier_cross_disk
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {φ : ClosedCell 2 → W₀.Carrier} (hφ : IsSmoothEmbedding (𝓡∂ 2) W₀.model ∞ φ) :
    IsSmoothEmbedding (𝓡∂ 2) W₁.model ∞ (e ∘ φ) := by
  have hs₀ : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at h1
  have hs₀I : ∀ v : EuclideanSpace ℝ (Fin 2),
      v + EuclideanSpace.single 1 1 ∈ range (𝓡∂ 2) ↔ v ∈ range (𝓡∂ 2) := by
    intro v
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp
  exact DifferentialGeometry.Geometry.Manifold.isSmoothEmbedding_comp_diffeomorph (IQ := 𝓡∂ 2) _ hs₀ hs₀I e hφ

end Disk

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}

def ZeroDomains.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (Z : ZeroDomains W₀) : ZeroDomains W₁ where
  count := Z.count
  piece i := (Z.piece i).mapCarrier e
  disjoint i j hij := by
    change Disjoint (range ((Z.piece i).mapCarrier e).map)
      (range ((Z.piece j).mapCarrier e).map)
    rw [PieceEmbedding.range_mapCarrier, PieceEmbedding.range_mapCarrier]
    exact (disjoint_image_iff e.injective).mpr (Z.disjoint hij)
  ratio i := Z.ratio i ∘ e.symm
  near i := ⟨e '' Z.near i, e.toHomeomorph.isOpenMap _ (Z.near i).isOpen⟩
  near_interior i := by
    exact (image_mono (Z.near_interior i)).trans (le_of_eq
      (show e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) from
        e.image_interior (by simp)))
  ratio_smooth i := Diffeomorph.contMDiff_comp_symm e (Z.ratio_smooth i)
  ratio_regular i y hy :=
    _root_.DifferentialGeometry.mfderiv_comp_symm_ne_zero e ((Z.ratio_smooth i).mdifferentiableAt (by simp)) (Z.ratio_regular i (e.symm y) hy)
  zero_subset_near i y hy := ⟨e.symm y, Z.zero_subset_near i hy, e.apply_symm_apply y⟩
  boundary_eq i := by
    rw [PieceEmbedding.pieceBoundary_mapCarrier, Z.boundary_eq i]
    exact e.image_eq_preimage_symm (Z.ratio i ⁻¹' {0})
  range_eq i := by
    rw [PieceEmbedding.range_mapCarrier, Z.range_eq i]
    exact e.image_eq_preimage_symm (Z.ratio i ⁻¹' Iic 0)
  model i := match Z.model i with
    | .inl m => .inl m.ofMap
    | .inr ⟨⟨piece, hbe, Q, metric, nonneg, ident⟩, hC⟩ => .inr
        ⟨ClosedZeroPiece.ofMap ⟨piece, hbe, Q, metric, nonneg, ident⟩ (e ∘ piece.map)
          (piece.mapCarrier e).smooth (piece.mapCarrier e).mfderiv_bijective
          (piece.mapCarrier e).injective, by subst hC; rfl⟩

section ZeroTransport

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (Z : ZeroDomains W₀)

theorem ZeroDomains.mapCarrier_range (i : Fin Z.count) :
    range ((Z.mapCarrier e).piece i).map = e '' range (Z.piece i).map :=
  PieceEmbedding.range_mapCarrier e (Z.piece i)

theorem ZeroDomains.mapCarrier_union :
    ⋃ i, range ((Z.mapCarrier e).piece i).map = e '' ⋃ i, range (Z.piece i).map := by
  rw [image_iUnion]
  exact iUnion_congr fun i => Z.mapCarrier_range e i

end ZeroTransport

def CircleBundle.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (R : CircleBundle W₀) : CircleBundle W₁ where
  Base := R.Base
  domain := e.imageOpens R.domain
  domain_interior := by
    exact (image_mono R.domain_interior).trans (le_of_eq
      (show e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) from
        e.image_interior (by simp)))
  proj := R.proj.comp ⟨e.restrictOpens R.domain, (e.restrictOpens R.domain).continuous⟩
  proj_smooth := R.proj_smooth.comp (e.restrictOpens R.domain).contMDiff
  proj_submersion x := by
    have hp : MDifferentiableAt W₀.model (𝓡 2) R.proj (e.restrictOpens R.domain x) :=
      (R.proj_smooth _).mdifferentiableAt (by simp)
    have hr : MDifferentiableAt W₁.model W₀.model (e.restrictOpens R.domain) x :=
      (e.restrictOpens R.domain).mdifferentiable (by simp) x
    change Surjective (mfderiv W₁.model (𝓡 2) (R.proj ∘ e.restrictOpens R.domain) x)
    rw [mfderiv_comp x hp hr]
    exact (R.proj_submersion _).comp (Diffeomorph.isInvertible_mfderiv (x := x) (e.restrictOpens R.domain) (by simp)).surjective
  neighborhood := R.neighborhood
  mem_neighborhood := R.mem_neighborhood
  trivialization c := ((e.restrictOpens R.domain).restrictPreimage
    (Opens.comap R.proj (R.neighborhood c))).trans (R.trivialization c)
  projection_trivialization c x := R.projection_trivialization c _
  cbase := R.cbase
  cbase_compact := R.cbase_compact

section CircleTransport

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (R : CircleBundle W₀)

theorem CircleBundle.mapCarrier_region :
    (R.mapCarrier e).region = e '' R.region := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e.restrictOpens R.domain x, ⟨_, hx, rfl⟩, e.apply_symm_apply x.1⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(e.restrictOpens R.domain).symm z, ?_, rfl⟩
    change R.proj (e.restrictOpens R.domain ((e.restrictOpens R.domain).symm z)) ∈ R.cbase
    rw [Diffeomorph.apply_symm_apply]
    exact hz

theorem CircleBundle.mapCarrier_fibre (c : R.Base) :
    (R.mapCarrier e).fibre c = e '' R.fibre c := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e.restrictOpens R.domain x, ⟨_, hx, rfl⟩, e.apply_symm_apply x.1⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(e.restrictOpens R.domain).symm z, ?_, rfl⟩
    change R.proj (e.restrictOpens R.domain ((e.restrictOpens R.domain).symm z)) = c
    rw [Diffeomorph.apply_symm_apply]
    exact hz

end CircleTransport

section EdgeTransport

attribute [local instance] diskChartsBase

def EdgeBundle.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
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
    exact (P.proj_submersion _).comp (Diffeomorph.isInvertible_mfderiv (x := x) (e.restrictOpens P.source) (by simp)).surjective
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
    obtain ⟨v, rfl⟩ := (Diffeomorph.isInvertible_mfderiv (x := x) (e.restrictOpens P.source) (by simp)).surjective w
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

theorem EdgeBundle.mapCarrier_edgePiece (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (P : EdgeBundle W₀) :
    (P.mapCarrier e).edgePiece = e '' P.edgePiece :=
  e.image_restrictOpens P.source (fun y => P.proj y ∈ P.cbase ∧ P.height y ≤ P.level)

end EdgeTransport

def CuspCores.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} (C : CuspCores W₀ E) : CuspCores W₁ (E.mapCarrier e) where
  ports := E.mapCarrier_ports e C.ports
  piece b := (C.piece b).mapCarrier e
  product b := C.product b
  external_end b t := by
    rw [PieceEmbedding.mapCarrier_map, BoundaryTori.mapCarrier_torusMap]
    exact congrArg e (C.external_end b t)
  collar_owned b := by
    rw [E.mapCarrier_target, PieceEmbedding.range_mapCarrier]
    exact image_mono (C.collar_owned b)
  collar_closure_off b := by
    rw [E.mapCarrier_target]
    have hc : closure (e '' (E.collar b).target) = e '' closure (E.collar b).target := by
      simpa only [Diffeomorph.coe_toHomeomorph] using
        (e.toHomeomorph.image_closure (E.collar b).target).symm
    rw [hc]
    change Disjoint (e '' closure (E.collar b).target)
      (range (e ∘ fun t => (C.piece b).map (C.product b (t, iccEnd true))))
    rw [range_comp]
    exact (disjoint_image_iff e.injective).mpr (C.collar_closure_off b)
  disjoint b b' hbb' := by
    change Disjoint (range ((C.piece b).mapCarrier e).map)
      (range ((C.piece b').mapCarrier e).map)
    rw [PieceEmbedding.range_mapCarrier, PieceEmbedding.range_mapCarrier]
    exact (disjoint_image_iff e.injective).mpr (C.disjoint hbb')
  cuspFn b := C.cuspFn b ∘ e.symm
  near b := ⟨e '' C.near b, e.toHomeomorph.isOpenMap _ (C.near b).isOpen⟩
  near_interior b := by
    exact (image_mono (C.near_interior b)).trans (le_of_eq
      (show e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) from
        e.image_interior (by simp)))
  fn_smooth b := (C.fn_smooth b).comp e.symm.contMDiff.contMDiffOn fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    change e.symm (e y) ∈ C.near b
    rw [e.symm_apply_apply]
    exact hy
  fn_regular b x hx h0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hy0 : C.cuspFn b y = 0 := by
      change C.cuspFn b (e.symm (e y)) = 0 at h0
      rwa [e.symm_apply_apply] at h0
    have hd : MDifferentiableAt W₀.model 𝓘(ℝ, ℝ) (C.cuspFn b) y :=
      ((C.fn_smooth b y hy).contMDiffAt ((C.near b).isOpen.mem_nhds hy)).mdifferentiableAt
        (by simp)
    refine _root_.DifferentialGeometry.mfderiv_comp_symm_ne_zero e ?_ ?_
    · rw [e.symm_apply_apply]
      exact hd
    · rw [e.symm_apply_apply]
      exact C.fn_regular b y hy hy0
  internal_eq b := by
    change range (e ∘ fun t => (C.piece b).map (C.product b (t, iccEnd true))) =
      {x | x ∈ e '' C.near b ∧ (C.cuspFn b ∘ e.symm) x = 0}
    rw [range_comp, C.internal_eq b]
    exact (e.image_setOf _ (C.cuspFn b) (fun r => r = 0)).symm
  near_eq b := by
    change range ((C.piece b).mapCarrier e).map ∩ e '' C.near b = _
    rw [PieceEmbedding.range_mapCarrier, ← image_inter (f := (e : W₀.Carrier → W₁.Carrier))
      e.injective, C.near_eq b]
    exact (e.image_setOf _ (C.cuspFn b) (fun r => r ≤ 0)).symm
  internalModelFace b := C.internalModelFace b
  internalModelFace_eq b := C.internalModelFace_eq b
  externalModelFace b := C.externalModelFace b
  externalModelFace_eq b := C.externalModelFace_eq b
  modelFace_cases b := C.modelFace_cases b

theorem CuspCores.mapCarrier_range (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} (C : CuspCores W₀ E) (b : Fin n) :
    range ((C.mapCarrier e).piece b).map = e '' range (C.piece b).map ∧
      (C.mapCarrier e).cuspFn b = C.cuspFn b ∘ e.symm :=
  ⟨PieceEmbedding.range_mapCarrier e (C.piece b), rfl⟩

def CuspCores.ofBoundaryEmpty {W : CompactCarrier.{u}}
    (h : W.model.boundary W.Carrier = ∅) : CuspCores W (BoundaryTori.empty W) where
  ports := by rw [h, BoundaryTori.empty_image]
  piece b := b.elim0
  product b := b.elim0
  external_end b := b.elim0
  collar_owned b := b.elim0
  collar_closure_off b := b.elim0
  disjoint b := b.elim0
  cuspFn b := b.elim0
  near b := b.elim0
  near_interior b := b.elim0
  fn_smooth b := b.elim0
  fn_regular b := b.elim0
  internal_eq b := b.elim0
  near_eq b := b.elim0
  internalModelFace b := b.elim0
  internalModelFace_eq b := b.elim0
  externalModelFace b := b.elim0
  externalModelFace_eq b := b.elim0
  modelFace_cases b := b.elim0

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.mapCarrier_empty
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) :
    (BoundaryTori.empty W₀).mapCarrier e = BoundaryTori.empty W₁ := by
  have h : ∀ a b : Fin 0 → PartialDiffeomorph halfCollarModel W₁.model
      (Torus × EuclideanHalfSpace 1) W₁.Carrier ∞, a = b := fun a b => funext fun i => i.elim0
  unfold BoundaryTori.mapCarrier BoundaryTori.empty
  congr 1
  exact h _ _

def _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SlimModel.mapCarrier
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {P : PieceEmbedding W₀} (m : SlimModel P) : SlimModel (P.mapCarrier e) :=
  m.ofMap

theorem slimModelIsInterval_mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {P : PieceEmbedding W₀} {m : SlimModel P} :
    slimModelIsInterval (m.mapCarrier e) ↔ slimModelIsInterval m := by
  cases m <;> exact Iff.rfl

theorem slimModelEnd_mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {P : PieceEmbedding W₀} (m : SlimModel P) (b : Bool) :
    slimModelEnd (m.mapCarrier e) b = slimModelEnd m b := by
  cases m <;> rfl

def slimEndOfMap (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) {count : ℕ}
    {piece : Fin count → PieceEmbedding W₀} (model : ∀ j, SlimModel (piece j))
    (x : SlimEnd (fun j => (model j).mapCarrier e)) : SlimEnd model :=
  ⟨x.1, (slimModelIsInterval_mapCarrier e (m := model x.1.1)).mp x.2⟩

def SlimPieces.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) :
    SlimPieces W₁ (Z.mapCarrier e) (C.mapCarrier e) where
  count := S.count
  piece j := (S.piece j).mapCarrier e
  model j := (S.model j).mapCarrier e
  disjoint j j' hjj' := by
    change Disjoint (range ((S.piece j).mapCarrier e).map)
      (range ((S.piece j').mapCarrier e).map)
    rw [PieceEmbedding.range_mapCarrier, PieceEmbedding.range_mapCarrier]
    exact (disjoint_image_iff e.injective).mpr (S.disjoint hjj')
  endFace x := S.endFace (slimEndOfMap e S.model x)
  endFace_eq x := by
    rw [S.endFace_eq, slimModelEnd_mapCarrier]
    rfl
  endFace_exhausted j F := by
    obtain ⟨b, h, hF⟩ := S.endFace_exhausted j F
    exact ⟨b, (slimModelIsInterval_mapCarrier e (m := S.model j)).mpr h, hF⟩
  endKind x := S.endKind (slimEndOfMap e S.model x)
  endFn x := S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩ ∘ e.symm
  endNear x := e.imageOpens (S.endNear ⟨slimEndOfMap e S.model x.1, x.2⟩)
  endNear_interior x := by
    exact (image_mono (S.endNear_interior _)).trans (le_of_eq
      (show e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) from
        e.image_interior (by simp)))
  endFn_smooth x := (S.endFn_smooth _).comp e.symm.contMDiff.contMDiffOn fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hy
    change e.symm (e z) ∈ S.endNear _
    rw [e.symm_apply_apply]
    exact hz
  endFn_regular x y hy h0 := by
    obtain ⟨z, hz, rfl⟩ := hy
    have hz0 : S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩ z = 0 := by
      change S.endFn _ (e.symm (e z)) = 0 at h0
      rwa [e.symm_apply_apply] at h0
    have hd : MDifferentiableAt W₀.model 𝓘(ℝ, ℝ)
        (S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩) z :=
      ((S.endFn_smooth _ z hz).contMDiffAt ((S.endNear _).isOpen.mem_nhds hz)).mdifferentiableAt
        (by simp)
    refine _root_.DifferentialGeometry.mfderiv_comp_symm_ne_zero e ?_ ?_
    · rw [e.symm_apply_apply]
      exact hd
    · rw [e.symm_apply_apply]
      exact S.endFn_regular _ z hz hz0
  endFn_level x := by
    have h := S.endFn_level ⟨slimEndOfMap e S.model x.1, x.2⟩
    have hA := (e.image_setOf (S.endNear ⟨slimEndOfMap e S.model x.1, x.2⟩)
      (S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩) (fun r => r = 0)).trans
      (congrArg (fun s => e '' s) h.symm)
    refine Eq.trans ?_ hA.symm
    rw [slimModelEnd_mapCarrier]
    exact image_comp e _ _
  endFn_eq x := by
    have h := S.endFn_eq ⟨slimEndOfMap e S.model x.1, x.2⟩
    have hA := (e.image_setOf (S.endNear ⟨slimEndOfMap e S.model x.1, x.2⟩)
      (S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩) (fun r => r ≤ 0)).trans
      (congrArg (fun s => e '' s) h.symm)
    refine Eq.trans ?_ hA.symm
    change range (e ∘ (S.piece x.1.1.1).map) ∩
        e '' (S.endNear ⟨slimEndOfMap e S.model x.1, x.2⟩ : Set W₀.Carrier) = _
    rw [range_comp, image_inter (f := (e : W₀.Carrier → W₁.Carrier)) e.injective]
    rfl

theorem SlimPieces.mapCarrier_union (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) :
    (S.mapCarrier e).union = e '' S.union := by
  rw [SlimPieces.union, SlimPieces.union, image_iUnion]
  exact iUnion_congr fun j => PieceEmbedding.range_mapCarrier e (S.piece j)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
