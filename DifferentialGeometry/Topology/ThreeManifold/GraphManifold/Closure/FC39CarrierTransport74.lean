import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0Junctions
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySphereRecCertRestrict
import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W₀ W₁ : CompactCarrier.{u}}

theorem mfderiv_diffeo_bijective_R74 {EN HN EN' HN' : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] [NormedAddCommGroup EN'] [NormedSpace ℝ EN']
    [TopologicalSpace HN'] {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'}
    {N N' : Type*} [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace N']
    [ChartedSpace HN' N'] (e : N ≃ₘ⟮I, I'⟯ N') (x : N) : Bijective (mfderiv I I' e x) := by
  have h := (e.mfderivToContinuousLinearEquiv (by simp) x).bijective
  rwa [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe] at h

def PieceEmbedding.ofComp74 {W : CompactCarrier.{u}} {EN HN : Type*} [NormedAddCommGroup EN]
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
    exact (mfderiv_diffeo_bijective_R74 e (j q)).comp (hjb q)
  injective := e.injective.comp hji

theorem PieceEmbedding.ofComp74_range {W : CompactCarrier.{u}} {EN HN : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    (Q : Type u) [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q]
    [IsManifold (𝓡∂ 3) ∞ Q] [CompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [ConnectedSpace Q] (j : Q → N) (hj : ContMDiff (𝓡∂ 3) I ∞ j)
    (hjb : ∀ q, Bijective (mfderiv (𝓡∂ 3) I j q)) (hji : Injective j)
    (e : N ≃ₘ⟮I, W.model⟯ W.Carrier) :
    range (PieceEmbedding.ofComp74 Q j hj hjb hji e).map = e '' range j ∧
      FC39P0.pieceBoundary (PieceEmbedding.ofComp74 Q j hj hjb hji e) =
        e '' (j '' (𝓡∂ 3).boundary Q) :=
  ⟨range_comp e j, image_comp e j _⟩

theorem mapCarrier74_facts (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (P : PieceEmbedding W₀) :
    ContMDiff (𝓡∂ 3) W₁.model ∞ (e ∘ P.map) ∧
      (∀ q, Bijective (mfderiv (𝓡∂ 3) W₁.model (e ∘ P.map) q)) ∧ Injective (e ∘ P.map) := by
  refine ⟨e.contMDiff.comp P.smooth, fun q => ?_, e.injective.comp P.injective⟩
  have hd : MDifferentiableAt (𝓡∂ 3) W₀.model P.map q := P.mdifferentiable_map q
  have he : MDifferentiableAt W₀.model W₁.model e (P.map q) := e.mdifferentiable (by simp) _
  rw [mfderiv_comp q he hd]
  exact (mfderiv_diffeo_bijective_R74 e (P.map q)).comp (P.mfderiv_bijective q)

def PieceEmbedding.mapCarrier74 (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (P : PieceEmbedding W₀) : PieceEmbedding W₁ :=
  P.ofMap (e ∘ P.map) (mapCarrier74_facts e P).1 (mapCarrier74_facts e P).2.1
    (mapCarrier74_facts e P).2.2

section Primitive

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)

theorem PieceEmbedding.mapCarrier74_map (P : PieceEmbedding W₀) :
    (P.mapCarrier74 e).map = e ∘ P.map :=
  rfl

theorem PieceEmbedding.range_mapCarrier74 (P : PieceEmbedding W₀) :
    range (P.mapCarrier74 e).map = e '' range P.map :=
  range_comp e P.map

theorem PieceEmbedding.pieceBoundary_mapCarrier74 (P : PieceEmbedding W₀) :
    FC39P0.pieceBoundary (P.mapCarrier74 e) = e '' FC39P0.pieceBoundary P :=
  image_comp e P.map _

end Primitive

section Generic

variable {EN HN EN' HN' : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [TopologicalSpace HN']
  {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'} {N N' : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace N'] [ChartedSpace HN' N']
  (e : N ≃ₘ⟮I, I'⟯ N')

theorem image_interior_R74 (A : Set N) : e '' interior A = interior (e '' A) :=
  e.toHomeomorph.image_interior A

theorem image_frontier_R74 (A : Set N) : e '' frontier A = frontier (e '' A) :=
  e.toHomeomorph.image_frontier A

theorem image_closure_R74 (A : Set N) : e '' closure A = closure (e '' A) :=
  e.toHomeomorph.image_closure A

theorem relInt_image_R74 (A S : Set N) :
    FC39P0.relInt (e '' A) (e '' S) = e '' FC39P0.relInt A S := by
  ext y
  change y ∈ Subtype.val '' interior (Subtype.val ⁻¹' (e '' S) : Set (e '' A)) ↔
    y ∈ e '' (Subtype.val '' interior (Subtype.val ⁻¹' S : Set A))
  rw [mem_image_interior_preimage_val_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, O, hO, hxO, hOA⟩
    refine ⟨x, mem_image_interior_preimage_val_iff.mpr ⟨hx, e ⁻¹' O, hO.preimage e.continuous,
      hxO, fun z hz => ?_⟩, rfl⟩
    obtain ⟨z', hz', hzz⟩ := hOA ⟨hz.1, z, hz.2, rfl⟩
    rw [← e.injective hzz]
    exact hz'
  · rintro ⟨x, hx', rfl⟩
    obtain ⟨hx, O, hO, hxO, hOA⟩ := mem_image_interior_preimage_val_iff.mp hx'
    refine ⟨⟨x, hx, rfl⟩, e '' O, e.toHomeomorph.isOpenMap O hO, ⟨x, hxO, rfl⟩, ?_⟩
    rintro _ ⟨⟨z, hzO, rfl⟩, w, hw, hwz⟩
    rw [e.injective hwz] at hw
    exact ⟨z, hOA ⟨hzO, hw⟩, rfl⟩

theorem preimage_symm_R74 {Y : Type*} (f : N → Y) (T : Set Y) :
    (f ∘ e.symm) ⁻¹' T = e '' (f ⁻¹' T) := by
  ext y
  constructor
  · intro hy
    exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    change f (e.symm (e x)) ∈ T
    rw [e.symm_apply_apply]
    exact hx

end Generic

section Primitive2

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)

theorem image_interior_carrier_R74 :
    e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) :=
  e.image_interior (by simp)

theorem contMDiff_comp_symm_R74 {f : W₀.Carrier → ℝ}
    (hf : ContMDiff W₀.model 𝓘(ℝ, ℝ) ∞ f) : ContMDiff W₁.model 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) :=
  hf.comp e.symm.contMDiff

theorem mfderiv_comp_symm_ne_zero_R74 {f : W₀.Carrier → ℝ}
    (hf : ContMDiff W₀.model 𝓘(ℝ, ℝ) ∞ f) {y : W₁.Carrier}
    (hy : mfderiv W₀.model 𝓘(ℝ, ℝ) f (e.symm y) ≠ 0) :
    mfderiv W₁.model 𝓘(ℝ, ℝ) (f ∘ e.symm) y ≠ 0 := by
  have hd : MDifferentiableAt W₀.model 𝓘(ℝ, ℝ) f (e.symm y) := hf.mdifferentiableAt (by simp)
  have he : MDifferentiableAt W₁.model W₀.model e.symm y := e.symm.mdifferentiable (by simp) _
  rw [mfderiv_comp y hd he]
  intro h0
  apply hy
  ext v
  obtain ⟨u, rfl⟩ := (mfderiv_diffeo_bijective_R74 e.symm y).2 v
  exact congrArg (fun L => L u) h0

end Primitive2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W₀ W₁ : CompactCarrier.{u}}

def ZeroDomains.mapCarrier74 (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (Z : ZeroDomains W₀) : ZeroDomains W₁ where
  count := Z.count
  piece i := (Z.piece i).mapCarrier74 e
  disjoint i j hij := by
    change Disjoint (range ((Z.piece i).mapCarrier74 e).map)
      (range ((Z.piece j).mapCarrier74 e).map)
    rw [PieceEmbedding.range_mapCarrier74, PieceEmbedding.range_mapCarrier74]
    exact (disjoint_image_iff e.injective).mpr (Z.disjoint hij)
  ratio i := Z.ratio i ∘ e.symm
  near i := ⟨e '' Z.near i, e.toHomeomorph.isOpenMap _ (Z.near i).isOpen⟩
  near_interior i := by
    rw [← image_interior_carrier_R74 e]
    exact image_mono (Z.near_interior i)
  ratio_smooth i := contMDiff_comp_symm_R74 e (Z.ratio_smooth i)
  ratio_regular i y hy :=
    mfderiv_comp_symm_ne_zero_R74 e (Z.ratio_smooth i) (Z.ratio_regular i (e.symm y) hy)
  zero_subset_near i y hy := ⟨e.symm y, Z.zero_subset_near i hy, e.apply_symm_apply y⟩
  boundary_eq i := by
    rw [PieceEmbedding.pieceBoundary_mapCarrier74, Z.boundary_eq i]
    exact (preimage_symm_R74 e (Z.ratio i) {0}).symm
  range_eq i := by
    rw [PieceEmbedding.range_mapCarrier74, Z.range_eq i]
    exact (preimage_symm_R74 e (Z.ratio i) (Iic 0)).symm
  model i := match Z.model i with
    | .inl m => .inl m.ofMap
    | .inr ⟨⟨piece, hbe, Q, metric, nonneg, ident⟩, hC⟩ => .inr
        ⟨ClosedZeroPiece.ofMap ⟨piece, hbe, Q, metric, nonneg, ident⟩ (e ∘ piece.map)
          (mapCarrier74_facts e piece).1 (mapCarrier74_facts e piece).2.1
          (mapCarrier74_facts e piece).2.2, by subst hC; rfl⟩

section ZeroTransport

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (Z : ZeroDomains W₀)

theorem ZeroDomains.mapCarrier74_range (i : Fin Z.count) :
    range ((Z.mapCarrier74 e).piece i).map = e '' range (Z.piece i).map :=
  PieceEmbedding.range_mapCarrier74 e (Z.piece i)

theorem ZeroDomains.mapCarrier74_ratio (i : Fin Z.count) :
    (Z.mapCarrier74 e).ratio i = Z.ratio i ∘ e.symm :=
  rfl

theorem ZeroDomains.mapCarrier74_near (i : Fin Z.count) :
    ((Z.mapCarrier74 e).near i : Set W₁.Carrier) = e '' Z.near i :=
  rfl

theorem ZeroDomains.mapCarrier74_union :
    ⋃ i, range ((Z.mapCarrier74 e).piece i).map = e '' ⋃ i, range (Z.piece i).map := by
  rw [image_iUnion]
  exact iUnion_congr fun i => Z.mapCarrier74_range e i

end ZeroTransport

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
