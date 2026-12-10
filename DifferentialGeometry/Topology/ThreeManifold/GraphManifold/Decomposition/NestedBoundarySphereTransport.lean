module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawBoundaryGluing
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCarrier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.InteriorPatchTransport
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u v w z

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

variable {W : CompactCarrier.{u}} (T : TorusPresentation W)
  (i : Fin T.components.count) (D : CompactCarrier.{u})
  (e : D.Carrier ≃ₘ⟮D.model,
    (DifferentialGeometry.Topology.componentCarrier T.cutCarrier T.components i).model⟯
    (DifferentialGeometry.Topology.componentCarrier T.cutCarrier T.components i).Carrier)

def componentPatchInclusion (d : D.Carrier) :
    PartialDiffeomorph D.model T.cutCarrier.model D.Carrier T.cutCarrier.Carrier ∞ :=
  e.toPartialDiffeomorph.trans (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
    T.cutCarrier.model (T.components.piece i) ⟨e d⟩)

private theorem componentPatchInclusion_source (d : D.Carrier) :
    (T.componentPatchInclusion i D e d).source = univ := by
  ext y
  change (y ∈ (Set.univ : Set D.Carrier) ∧
    e y ∈ (Set.univ : Set (T.components.piece i))) ↔ y ∈ Set.univ
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ (e y)⟩⟩

private theorem componentPatchInclusion_apply (d y : D.Carrier) :
    T.componentPatchInclusion i D e d y = (e y).val := rfl

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type z} [TopologicalSpace X] [ChartedSpace H X]
  (p : PartialDiffeomorph I D.model X D.Carrier ∞)
  (x : X) (hx : x ∈ p.source) (hI : p.target ⊆ D.interior)

def componentInteriorPatch :
    PartialDiffeomorph I T.cutCarrier.model X T.cutCarrier.Carrier ∞ :=
  p.trans (T.componentPatchInclusion i D e (p x))

theorem componentInteriorPatch_source :
    (T.componentInteriorPatch i D e I p x).source = p.source := by
  ext y
  change (y ∈ p.source ∧ p y ∈ (T.componentPatchInclusion i D e (p x)).source) ↔ _
  rw [T.componentPatchInclusion_source]
  simp

include hI in
theorem componentInteriorPatch_interior :
    (T.componentInteriorPatch i D e I p x).target ⊆ T.cutCarrier.interior := by
  intro y hy
  let r := T.componentPatchInclusion i D e (p x)
  have hr : r.symm y ∈ r.source := r.toPartialEquiv.map_target hy.1
  have hi : D.model.IsInteriorPoint (r.symm y) := hI hy.2
  have hl := r.isLocalDiffeomorphAt D.model T.cutCarrier.model ∞ hr
  have ht := (hl.isInteriorPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)).mp hi
  have heq : r.toPartialEquiv (r.symm.toPartialEquiv y) = y :=
    r.toPartialEquiv.right_inv hy.1
  exact heq ▸ ht

def transportComponentPatch : PartialDiffeomorph I W.model X W.Carrier ∞ :=
  T.transportInteriorPatch I (T.componentInteriorPatch i D e I p x) x
    ((T.componentInteriorPatch_source i D e I p x).symm.subset hx)
    (T.componentInteriorPatch_interior i D e I p x hI)

theorem transportComponentPatch_source :
    (T.transportComponentPatch i D e I p x hx hI).source = p.source :=
  (T.transportInteriorPatch_source I (T.componentInteriorPatch i D e I p x) x
    ((T.componentInteriorPatch_source i D e I p x).symm.subset hx)
    (T.componentInteriorPatch_interior i D e I p x hI)).trans
    (T.componentInteriorPatch_source i D e I p x)

theorem transportComponentPatch_apply (y : X) (hy : y ∈ p.source) :
    T.transportComponentPatch i D e I p x hx hI y = T.cutMap (e (p y)).val := by
  exact T.transportInteriorPatch_apply I (T.componentInteriorPatch i D e I p x) x
    ((T.componentInteriorPatch_source i D e I p x).symm.subset hx)
    (T.componentInteriorPatch_interior i D e I p x hI) y
    ((T.componentInteriorPatch_source i D e I p x).symm.subset hy)

theorem transportComponentPatch_interior :
    (T.transportComponentPatch i D e I p x hx hI).target ⊆ W.interior :=
  T.transportInteriorPatch_interior I (T.componentInteriorPatch i D e I p x) x
    ((T.componentInteriorPatch_source i D e I p x).symm.subset hx)
    (T.componentInteriorPatch_interior i D e I p x hI)

theorem transportComponentPatch_image (A : Set X) (hA : A ⊆ p.source) :
    (T.transportComponentPatch i D e I p x hx hI) '' A =
      T.cutMap '' ((fun y => (e (p y)).val) '' A) := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(e (p a)).val, ⟨a, ha, rfl⟩,
      (T.transportComponentPatch_apply i D e I p x hx hI a (hA ha)).symm⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, T.transportComponentPatch_apply i D e I p x hx hI a (hA ha)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u v w z

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable (C D : CompactCarrier.{u}) (hC : C.kind = .withBoundary) (hD : D.kind = .withBoundary)
  [ConnectedSpace C.Carrier] [ConnectedSpace D.Carrier]

def boundaryCanonicalRightDiffeomorph (K : CompactCarrier.{u}) (DK : K.Components)
    (hcut : K = C.withBoundarySum D hC hD)
    (hc : (hcut ▸ DK) = rawBoundarySumComponents C D hC hD)
    (i : Fin DK.count) (hi : i.val = 1) :
    D.Carrier ≃ₘ⟮D.model, (DifferentialGeometry.Topology.componentCarrier K DK i).model⟯
      (DifferentialGeometry.Topology.componentCarrier K DK i).Carrier := by
  subst K
  cases hc
  have he : i = rawBoundaryRightIndex C D hC hD := Fin.ext hi
  subst i
  exact rawBoundaryRightDiffeomorph C D hC hD

theorem boundaryCanonicalRightDiffeomorph_apply (K : CompactCarrier.{u}) (DK : K.Components)
    (hcut : K = C.withBoundarySum D hC hD)
    (hc : (hcut ▸ DK) = rawBoundarySumComponents C D hC hD)
    (i : Fin DK.count) (hi : i.val = 1) (y : D.Carrier) :
    (boundaryCanonicalRightDiffeomorph C D hC hD K DK hcut hc i hi y).val =
      hcut.symm ▸ (Sum.inr y : (C.withBoundarySum D hC hD).Carrier) := by
  subst K
  cases hc
  have he : i = rawBoundaryRightIndex C D hC hD := Fin.ext hi
  subst i
  exact rawBoundaryRightDiffeomorph_apply C D hC hD y

private theorem carrierCast_injective {K S : CompactCarrier.{u}} (h : K = S) :
    Injective (fun x : S.Carrier => (h.symm ▸ x : K.Carrier)) := by
  cases h
  exact fun x y he => he

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

variable {W : CompactCarrier.{u}} (T : TorusPresentation W)

theorem cutMap_eq_of_mem_interior {a b : T.cutCarrier.Carrier}
    (ha : a ∈ T.cutCarrier.interior) (he : T.cutMap a = T.cutMap b) : a = b := by
  apply T.pairing.gluing.eq_of_rel_of_notMem
  · intro i hi
    have hb : T.cutCarrier.model.IsBoundaryPoint a := by
      change a ∈ T.cutCarrier.model.boundary T.cutCarrier.Carrier
      rw [T.cut_boundary_exhausted]
      exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
    exact (T.cutCarrier.model.isInteriorPoint_iff_not_isBoundaryPoint a).mp ha hb
  · exact Quotient.exact (T.reconstruction.injective he)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable (C D : CompactCarrier.{u}) (hC : C.kind = .withBoundary) (hD : D.kind = .withBoundary)
  [ConnectedSpace C.Carrier] [ConnectedSpace D.Carrier]
  {N : CompactCarrier.{u}} (T : TorusPresentation N)
  (hcut : T.cutCarrier = C.withBoundarySum D hC hD)
  (hc : (hcut ▸ T.components) = rawBoundarySumComponents C D hC hD)
  (i : Fin T.components.count) (hi : i.val = 1)
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type z} [TopologicalSpace X] [ChartedSpace H X]
  (p : PartialDiffeomorph I D.model X D.Carrier ∞)
  (x : X) (hx : x ∈ p.source) (hI : p.target ⊆ D.interior)

def boundaryTransportedPatch : PartialDiffeomorph I N.model X N.Carrier ∞ :=
  T.transportComponentPatch i D
    (boundaryCanonicalRightDiffeomorph C D hC hD T.cutCarrier T.components hcut hc i hi)
    I p x hx hI

theorem boundaryTransportedPatch_source :
    (boundaryTransportedPatch C D hC hD T hcut hc i hi I p x hx hI).source = p.source :=
  T.transportComponentPatch_source i D
    (boundaryCanonicalRightDiffeomorph C D hC hD T.cutCarrier T.components hcut hc i hi)
    I p x hx hI

theorem boundaryTransportedPatch_interior :
    (boundaryTransportedPatch C D hC hD T hcut hc i hi I p x hx hI).target ⊆ N.interior :=
  T.transportComponentPatch_interior i D
    (boundaryCanonicalRightDiffeomorph C D hC hD T.cutCarrier T.components hcut hc i hi)
    I p x hx hI

theorem boundaryTransportedPatch_apply (y : X) (hy : y ∈ p.source) :
    boundaryTransportedPatch C D hC hD T hcut hc i hi I p x hx hI y =
      T.cutMap (hcut.symm ▸ (Sum.inr (p y) : (C.withBoundarySum D hC hD).Carrier)) := by
  exact (T.transportComponentPatch_apply i D
    (boundaryCanonicalRightDiffeomorph C D hC hD T.cutCarrier T.components hcut hc i hi)
    I p x hx hI y hy).trans (congrArg T.cutMap
      (boundaryCanonicalRightDiffeomorph_apply C D hC hD
        T.cutCarrier T.components hcut hc i hi (p y)))

include hc i hi hI in
private theorem boundaryTransportedPatch_native_interior (y : X) (hy : y ∈ p.source) :
    (hcut.symm ▸ (Sum.inr (p y) : (C.withBoundarySum D hC hD).Carrier)) ∈
      T.cutCarrier.interior := by
  let e := boundaryCanonicalRightDiffeomorph C D hC hD
    T.cutCarrier T.components hcut hc i hi
  let r := e.toPartialDiffeomorph.trans
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
      T.cutCarrier.model (T.components.piece i) ⟨e (p y)⟩)
  have hr : p y ∈ r.source := by
    change p y ∈ univ ∧ e (p y) ∈ univ
    exact ⟨mem_univ _, mem_univ _⟩
  have hp : D.model.IsInteriorPoint (p y) := hI (p.map_source hy)
  have hl := r.isLocalDiffeomorphAt D.model T.cutCarrier.model ∞ hr
  have hb := (hl.isInteriorPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)).mp hp
  change T.cutCarrier.model.IsInteriorPoint (e (p y)).val at hb
  rwa [boundaryCanonicalRightDiffeomorph_apply] at hb

variable {n : ℕ} (E1 : Geometrization.GraphPresentation.BoundaryTori C 1) (E2 : Geometrization.GraphPresentation.BoundaryTori D (n + 1))
  (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
  (hrev : ReversesBoundaryOrientation (C.withBoundarySum D hC hD)
    (boundaryPortLeftCollar C D hC hD E1)
    (fun q => boundaryPortRightCollar C D hC hD E2 0 (f q.1, q.2)))
  (e : (boundaryPortPairing C D hC hD E1 E2 f hrev).QuotientSpace ≃ₜ N.Carrier)
  (hsquare : ∀ a, e ((boundaryPortPairing C D hC hD E1 E2 f hrev).quotientMap a) =
    T.cutMap (hcut.symm ▸ a))

include hsquare in
theorem boundaryTransportedPatch_square (y : X) (hy : y ∈ p.source) :
    boundaryTransportedPatch C D hC hD T hcut hc i hi I p x hx hI y =
      e ((boundaryPortPairing C D hC hD E1 E2 f hrev).quotientMap (Sum.inr (p y))) :=
  (boundaryTransportedPatch_apply C D hC hD T hcut hc i hi I p x hx hI y hy).trans
    (hsquare (Sum.inr (p y))).symm

include hI hsquare in
theorem boundaryTransportedPatch_external_disjoint
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn : T.externalCount = n)
    (hport : ∀ r q, q ∈ halfCollarSource →
      T.external.collar (Fin.cast hn.symm r) q =
        e ((boundaryPortPairing C D hC hD E1 E2 f hrev).quotientMap
          (Sum.inr (E2.collar r.succ (q.1, halfSpaceScale hδ q.2)))))
    (havoid : ∀ r, Disjoint p.target (E2.collar r).target) :
    ∀ r, Disjoint
      (boundaryTransportedPatch C D hC hD T hcut hc i hi I p x hx hI).target
      (T.external.collar (Fin.cast hn.symm r)).target := by
  intro r
  apply disjoint_left.mpr
  intro y hyp hyt
  let d := boundaryTransportedPatch C D hC hD T hcut hc i hi I p x hx hI
  let a := d.symm y
  have ha : a ∈ p.source := by
    rw [← boundaryTransportedPatch_source C D hC hD T hcut hc i hi I p x hx hI]
    exact d.map_target hyp
  let q := (T.external.collar (Fin.cast hn.symm r)).symm y
  have hq : q ∈ halfCollarSource := by
    rw [← T.external.source_eq]
    exact (T.external.collar (Fin.cast hn.symm r)).map_target hyt
  have hscaled := halfSpaceScale_mem hδ hδ1 hq
  have heq : T.cutMap (hcut.symm ▸ (Sum.inr (p a) :
      (C.withBoundarySum D hC hD).Carrier)) =
      T.cutMap (hcut.symm ▸ (Sum.inr (E2.collar r.succ
        (q.1, halfSpaceScale hδ q.2)) : (C.withBoundarySum D hC hD).Carrier)) := by
    calc
      T.cutMap (hcut.symm ▸ (Sum.inr (p a) :
          (C.withBoundarySum D hC hD).Carrier)) = d a :=
        (boundaryTransportedPatch_apply C D hC hD T hcut hc i hi I p x hx hI a ha).symm
      _ = y := d.right_inv hyp
      _ = T.external.collar (Fin.cast hn.symm r) q :=
        ((T.external.collar (Fin.cast hn.symm r)).right_inv hyt).symm
      _ = e ((boundaryPortPairing C D hC hD E1 E2 f hrev).quotientMap
          (Sum.inr (E2.collar r.succ (q.1, halfSpaceScale hδ q.2)))) := hport r q hq
      _ = _ := hsquare _
  have he := T.cutMap_eq_of_mem_interior
    (boundaryTransportedPatch_native_interior C D hC hD T hcut hc i hi I p hI a ha) heq
  have hp : p a = E2.collar r.succ (q.1, halfSpaceScale hδ q.2) :=
    Sum.inr_injective (carrierCast_injective hcut he)
  exact (disjoint_left.mp (havoid r.succ)) (p.map_source ha)
    (hp.symm ▸ (E2.collar r.succ).map_source ((E2.source_eq r.succ).symm.subset hscaled))

include hc i hi hsquare in
theorem exists_boundarySphereCut
    (d : PartialDiffeomorph sphereSignedCollarModel D.model
      (ClosureSphere.{u} × ℝ) D.Carrier ∞)
    (hd : d.source = sphereSignedCollarSource) (hdI : d.target ⊆ D.interior)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn : T.externalCount = n)
    (hport : ∀ r q, q ∈ halfCollarSource →
      T.external.collar (Fin.cast hn.symm r) q =
        e ((boundaryPortPairing C D hC hD E1 E2 f hrev).quotientMap
          (Sum.inr (E2.collar r.succ (q.1, halfSpaceScale hδ q.2)))))
    (havoid : ∀ r, Disjoint d.target (E2.collar r).target) :
    ∃ q : PartialDiffeomorph sphereSignedCollarModel N.model
      (ClosureSphere.{u} × ℝ) N.Carrier ∞,
      q.source = sphereSignedCollarSource ∧ q.target ⊆ N.interior ∧
      (∀ z s, (z, s) ∈ sphereSignedCollarSource → q (z, s) =
        e ((boundaryPortPairing C D hC hD E1 E2 f hrev).quotientMap
          (Sum.inr (d (z, s))))) ∧
      ∃ (K : CompactCarrier.{u}) (B : MixedBoundaryCertificate K)
        (ht : B.torusCount = T.externalCount) (h2 : B.sphereCount = 2)
        (fold : K.Carrier → N.Carrier),
        K.kind = .withBoundary ∧ ContMDiff K.model N.model ∞ fold ∧ Surjective fold ∧
        (∀ a, ∃ A : TangentSpace K.model a ≃ₗ[ℝ] TangentSpace N.model (fold a),
          (∀ v, A v = mfderiv K.model N.model fold a v) ∧
          Orientation.map (Fin 3) A (K.orientation.orientation a) =
            N.orientation.orientation (fold a)) ∧
        (∀ r p, p ∈ halfCollarSource →
          fold (B.tori.collar (Fin.cast ht.symm r) p) = T.external.collar r p) ∧
        (∀ r z s (hs : 0 ≤ s), s < 1 →
          fold (B.sphere (Fin.cast h2.symm r) (z, halfSpacePoint s hs)) =
            e ((boundaryPortPairing C D hC hD E1 E2 f hrev).quotientMap
              (Sum.inr (d (z, if r.val = 0 then s else -s))))) ∧
        (∀ a b, fold a = fold b ↔ a = b ∨ ∃ z,
          (a = B.sphere (Fin.cast h2.symm 0) (z, halfZero) ∧
            b = B.sphere (Fin.cast h2.symm 1) (z, halfZero)) ∨
          (a = B.sphere (Fin.cast h2.symm 1) (z, halfZero) ∧
            b = B.sphere (Fin.cast h2.symm 0) (z, halfZero))) ∧
        ∃ ρ : Quotient (Setoid.ker fold) ≃ₜ N.Carrier,
          ∀ a, ρ (Quotient.mk'' a) = fold a := by
  let a : ClosureSphere.{u} × ℝ := (Classical.choice inferInstance, 0)
  have ha : a ∈ d.source := by
    rw [hd]
    exact ⟨mem_univ _, by norm_num [a]⟩
  let q := boundaryTransportedPatch C D hC hD T hcut hc i hi
    sphereSignedCollarModel d a ha hdI
  have hqs : q.source = sphereSignedCollarSource :=
    (boundaryTransportedPatch_source C D hC hD T hcut hc i hi
      sphereSignedCollarModel d a ha hdI).trans hd
  have hqI : q.target ⊆ N.interior := boundaryTransportedPatch_interior
    C D hC hD T hcut hc i hi sphereSignedCollarModel d a ha hdI
  have hq : ∀ z s, (z, s) ∈ sphereSignedCollarSource → q (z, s) =
      e ((boundaryPortPairing C D hC hD E1 E2 f hrev).quotientMap
        (Sum.inr (d (z, s)))) := by
    intro z s hzs
    exact boundaryTransportedPatch_square C D hC hD T hcut hc i hi
      sphereSignedCollarModel d a ha hdI E1 E2 f hrev e hsquare (z, s) (hd.symm.subset hzs)
  have hav : ∀ r, Disjoint (T.external.collar r).target q.target := by
    intro r
    have h := boundaryTransportedPatch_external_disjoint C D hC hD T hcut hc i hi
      sphereSignedCollarModel d a ha hdI E1 E2 f hrev e hsquare δ hδ hδ1 hn hport havoid
      (Fin.cast hn r)
    have hr : Fin.cast hn.symm (Fin.cast hn r) = r := Fin.ext rfl
    rw [hr] at h
    exact h.symm
  obtain ⟨K, B, ht, h2, fold, hk, hsm, hsurj, hO, hold, hsphere, hrel, ρ, hρ⟩ :=
    exists_sphereCutCarrier N q hqs hqI T.external T.external_exhausted hav
  refine ⟨q, hqs, hqI, hq, K, B, ht, h2, fold, hk, hsm, hsurj, hO, hold, ?_, hrel, ρ, hρ⟩
  intro r z s hs hs1
  rw [hsphere r z s hs hs1]
  apply hq
  exact ⟨mem_univ z, by split_ifs <;> constructor <;> linarith⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
open scoped Manifold ContDiff Topology

universe u
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
variable (C D : CompactCarrier.{u}) (hC : C.kind = .withBoundary)
  (hD : D.kind = .withBoundary) [ConnectedSpace C.Carrier] [ConnectedSpace D.Carrier]

def boundaryCanonicalLeftDiffeomorph (K : CompactCarrier.{u}) (DK : K.Components)
    (hcut : K = C.withBoundarySum D hC hD)
    (hcomp : (hcut ▸ DK) = rawBoundarySumComponents C D hC hD)
    (i : Fin DK.count) (hi : i.val = 0) :
    C.Carrier ≃ₘ⟮C.model, (DifferentialGeometry.Topology.componentCarrier K DK i).model⟯
      (DifferentialGeometry.Topology.componentCarrier K DK i).Carrier := by
  subst K
  cases hcomp
  have hindex : i = rawBoundaryLeftIndex C D hC hD := Fin.ext hi
  subst i
  exact rawBoundaryLeftDiffeomorph C D hC hD

theorem boundaryCanonicalLeftDiffeomorph_apply (K : CompactCarrier.{u}) (DK : K.Components)
    (hcut : K = C.withBoundarySum D hC hD)
    (hcomp : (hcut ▸ DK) = rawBoundarySumComponents C D hC hD)
    (i : Fin DK.count) (hi : i.val = 0) (y : C.Carrier) :
    (boundaryCanonicalLeftDiffeomorph C D hC hD K DK hcut hcomp i hi y).val =
      hcut.symm ▸ (Sum.inl y : (C.withBoundarySum D hC hD).Carrier) := by
  subst K
  cases hcomp
  have hindex : i = rawBoundaryLeftIndex C D hC hD := Fin.ext hi
  subst i
  exact rawBoundaryLeftDiffeomorph_apply C D hC hD y

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
variable (C W D : CompactCarrier.{u}) (hC : C.kind = .withBoundary)
  (hW : W.kind = .withBoundary) (hD : D.kind = .withBoundary)
  [ConnectedSpace C.Carrier] [ConnectedSpace W.Carrier] [ConnectedSpace D.Carrier]
  {N : CompactCarrier.{u}} (hN : N.kind = .withBoundary) [ConnectedSpace N.Carrier]
  (T1 : TorusPresentation N) (hcut1 : T1.cutCarrier = C.withBoundarySum W hC hW)
  (hcomp1 : (hcut1 ▸ T1.components) = rawBoundarySumComponents C W hC hW)
  (i1 : Fin T1.components.count) (hi1 : i1.val = 1)
  (Q : ConnectedClosedOrientedManifold.{u} 3) (T2 : TorusPresentation (Geometrization.carrier Q))
  (hcut2 : T2.cutCarrier = N.withBoundarySum D hN hD)
  (hcomp2 : (hcut2 ▸ T2.components) = rawBoundarySumComponents N D hN hD)
  (i2 : Fin T2.components.count) (hi2 : i2.val = 0)
  (d : PartialDiffeomorph sphereSignedCollarModel W.model
    (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (hI : d.target ⊆ W.interior)

def nestedBoundarySpherePoint : ClosureSphere.{u} × ℝ :=
  (Classical.arbitrary ClosureSphere, 0)

include hs in
omit [ConnectedSpace W.Carrier] in
theorem nestedBoundarySpherePoint_mem : nestedBoundarySpherePoint.{u} ∈ d.source := by
  apply hs.symm.subset
  change (Classical.arbitrary ClosureSphere.{u}) ∈ (univ : Set ClosureSphere.{u}) ∧
    (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1
  exact ⟨mem_univ _, by norm_num⟩

def nestedBoundarySphereFirst :
    PartialDiffeomorph sphereSignedCollarModel N.model (ClosureSphere.{u} × ℝ) N.Carrier ∞ :=
  boundaryTransportedPatch C W hC hW T1 hcut1 hcomp1 i1 hi1 sphereSignedCollarModel d
    nestedBoundarySpherePoint (nestedBoundarySpherePoint_mem W d hs) hI

omit [ConnectedSpace N.Carrier] in
theorem nestedBoundarySphereFirst_source :
    (nestedBoundarySphereFirst C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI).source = d.source :=
  boundaryTransportedPatch_source C W hC hW T1 hcut1 hcomp1 i1 hi1 sphereSignedCollarModel d
    nestedBoundarySpherePoint (nestedBoundarySpherePoint_mem W d hs) hI

omit [ConnectedSpace N.Carrier] in
theorem nestedBoundarySphereFirst_interior :
    (nestedBoundarySphereFirst C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI).target ⊆ N.interior :=
  boundaryTransportedPatch_interior C W hC hW T1 hcut1 hcomp1 i1 hi1 sphereSignedCollarModel d
    nestedBoundarySpherePoint (nestedBoundarySpherePoint_mem W d hs) hI

def nestedBoundarySpherePatch : PartialDiffeomorph sphereSignedCollarModel (𝓡 3)
  (ClosureSphere.{u} × ℝ) Q.Carrier ∞ :=
  T2.transportComponentPatch i2 N
    (boundaryCanonicalLeftDiffeomorph N D hN hD T2.cutCarrier T2.components
      hcut2 hcomp2 i2 hi2) sphereSignedCollarModel
    (nestedBoundarySphereFirst C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI)
    nestedBoundarySpherePoint
    ((nestedBoundarySphereFirst_source C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI).symm.subset
      (nestedBoundarySpherePoint_mem W d hs))
    (nestedBoundarySphereFirst_interior C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI)

local notation "dQ" => nestedBoundarySpherePatch C W D hC hW hD hN T1 hcut1 hcomp1 i1 hi1
  Q T2 hcut2 hcomp2 i2 hi2 d hs hI

theorem nestedBoundarySpherePatch_source : (dQ).source = d.source :=
  (T2.transportComponentPatch_source i2 N
    (boundaryCanonicalLeftDiffeomorph N D hN hD T2.cutCarrier T2.components
      hcut2 hcomp2 i2 hi2) sphereSignedCollarModel
    (nestedBoundarySphereFirst C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI)
    nestedBoundarySpherePoint
    ((nestedBoundarySphereFirst_source C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI).symm.subset
      (nestedBoundarySpherePoint_mem W d hs))
    (nestedBoundarySphereFirst_interior C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI)).trans
      (nestedBoundarySphereFirst_source C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI)

theorem nestedBoundarySpherePatch_full_source : (dQ).source = sphereSignedCollarSource :=
  (nestedBoundarySpherePatch_source C W D hC hW hD hN T1 hcut1 hcomp1 i1 hi1
    Q T2 hcut2 hcomp2 i2 hi2 d hs hI).trans hs

theorem nestedBoundarySpherePatch_interior : (dQ).target ⊆ (Geometrization.carrier Q).interior :=
  T2.transportComponentPatch_interior i2 N
    (boundaryCanonicalLeftDiffeomorph N D hN hD T2.cutCarrier T2.components
      hcut2 hcomp2 i2 hi2) sphereSignedCollarModel
    (nestedBoundarySphereFirst C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI)
    nestedBoundarySpherePoint
    ((nestedBoundarySphereFirst_source C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI).symm.subset
      (nestedBoundarySpherePoint_mem W d hs))
    (nestedBoundarySphereFirst_interior C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI)

theorem nestedBoundarySpherePatch_apply (p : ClosureSphere.{u} × ℝ)
    (hp : p ∈ sphereSignedCollarSource) :
    dQ p = T2.cutMap (hcut2.symm ▸ (Sum.inl
      (T1.cutMap (hcut1.symm ▸ (Sum.inr (d p) : (C.withBoundarySum W hC hW).Carrier))) :
        (N.withBoundarySum D hN hD).Carrier)) := by
  let dN := nestedBoundarySphereFirst C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI
  let eN := boundaryCanonicalLeftDiffeomorph N D hN hD T2.cutCarrier T2.components
    hcut2 hcomp2 i2 hi2
  have hsrcN := nestedBoundarySphereFirst_source C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI
  have hintN := nestedBoundarySphereFirst_interior C W hC hW T1 hcut1 hcomp1 i1 hi1 d hs hI
  have hmemN := hsrcN.symm.subset (nestedBoundarySpherePoint_mem W d hs)
  have hd1 := hsrcN.symm.subset (hs.symm.subset hp)
  have he1 := boundaryTransportedPatch_apply C W hC hW T1 hcut1 hcomp1 i1 hi1
      sphereSignedCollarModel d nestedBoundarySpherePoint (nestedBoundarySpherePoint_mem W d hs)
      hI p (hs.symm.subset hp)
  have heLeft := boundaryCanonicalLeftDiffeomorph_apply N D hN hD T2.cutCarrier T2.components
      hcut2 hcomp2 i2 hi2 (dN p)
  exact (T2.transportComponentPatch_apply i2 N eN sphereSignedCollarModel dN
      nestedBoundarySpherePoint hmemN hintN p hd1).trans
    ((congrArg T2.cutMap heLeft).trans (congrArg (fun y : N.Carrier => T2.cutMap
      (hcut2.symm ▸ (Sum.inl y : (N.withBoundarySum D hN hD).Carrier))) he1))

variable (E1 : Geometrization.GraphPresentation.BoundaryTori C 1) (EW : Geometrization.GraphPresentation.BoundaryTori W 2)
  (f1 : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
  (hr1 : ReversesBoundaryOrientation (C.withBoundarySum W hC hW)
    (boundaryPortLeftCollar C W hC hW E1)
    (fun p => boundaryPortRightCollar C W hC hW EW 0 (f1 p.1, p.2)))
  (e1 : (boundaryPortPairing C W hC hW E1 EW f1 hr1).QuotientSpace ≃ₜ N.Carrier)
  (hsquare1 : ∀ a, e1 ((boundaryPortPairing C W hC hW E1 EW f1 hr1).quotientMap a) =
    T1.cutMap (hcut1.symm ▸ a))
  (EN : Geometrization.GraphPresentation.BoundaryTori N 1) (ED : Geometrization.GraphPresentation.BoundaryTori D 1)
  (f2 : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
  (hr2 : ReversesBoundaryOrientation (N.withBoundarySum D hN hD)
    (boundaryPortLeftCollar N D hN hD EN)
    (fun p => boundaryPortRightCollar N D hN hD ED 0 (f2 p.1, p.2)))
  (e2 : (boundaryPortPairing N D hN hD EN ED f2 hr2).QuotientSpace ≃ₜ Q.Carrier)
  (hsquare2 : ∀ a, e2 ((boundaryPortPairing N D hN hD EN ED f2 hr2).quotientMap a) =
    T2.cutMap (hcut2.symm ▸ a))

include hsquare1 hsquare2 in
theorem nestedBoundarySpherePatch_square (p : ClosureSphere.{u} × ℝ)
    (hp : p ∈ sphereSignedCollarSource) :
    dQ p = e2 ((boundaryPortPairing N D hN hD EN ED f2 hr2).quotientMap
      (Sum.inl (e1 ((boundaryPortPairing C W hC hW E1 EW f1 hr1).quotientMap
        (Sum.inr (d p)))))) := by
  let pairC := boundaryPortPairing C W hC hW E1 EW f1 hr1
  let pairN := boundaryPortPairing N D hN hD EN ED f2 hr2
  let aC : (C.withBoundarySum W hC hW).Carrier := Sum.inr (d p)
  let aN : (N.withBoundarySum D hN hD).Carrier := Sum.inl (T1.cutMap (hcut1.symm ▸ aC))
  have h2 := hsquare2 aN
  have h1 := hsquare1 aC
  exact (nestedBoundarySpherePatch_apply C W D hC hW hD hN T1 hcut1 hcomp1 i1 hi1
      Q T2 hcut2 hcomp2 i2 hi2 d hs hI p hp).trans
    ((h2.symm).trans (congrArg (fun y : N.Carrier => e2 (pairN.quotientMap (Sum.inl y)))
      h1.symm))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
