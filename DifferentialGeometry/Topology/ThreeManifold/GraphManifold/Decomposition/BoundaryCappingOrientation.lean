module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryCappingCommutation
public import DifferentialGeometry.Topology.Manifold.BoundaryOrientationNaturality
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryPortPairing
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeNeighbourhoods
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section BoundarySphereSides

set_option autoImplicit false

noncomputable section

open Set Function Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable (C D : CompactCarrier.{u}) (hC : C.kind = .withBoundary) (hD : D.kind = .withBoundary)
  [ConnectedSpace C.Carrier] [ConnectedSpace D.Carrier]
  {n : ℕ} (E1 : Geometrization.GraphPresentation.BoundaryTori C 1) (E2 : Geometrization.GraphPresentation.BoundaryTori D (n + 1))
  (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
  (hrev : ReversesBoundaryOrientation (C.withBoundarySum D hC hD)
    (boundaryPortLeftCollar C D hC hD E1)
    (fun p => boundaryPortRightCollar C D hC hD E2 0 (f p.1, p.2)))

abbrev boundarySphereP := boundaryPortPairing C D hC hD E1 E2 f hrev

def boundarySphereSumSide (A : Bool → Set D.Carrier) (t0 t : Bool) :
    Set (C.Carrier ⊕ D.Carrier) :=
  {s | Sum.elim (Function.const C.Carrier (t = t0)) (fun x => x ∈ A t) s}

omit [ConnectedSpace D.Carrier] in
private theorem boundarySphereSide_eq_owner (A : Bool → Set D.Carrier)
    (hdisjoint : Disjoint (A false) (A true)) (t0 t : Bool) {x : D.Carrier}
    (hx : x ∈ A t0) : x ∈ A t ↔ t = t0 := by
  constructor
  · intro ht
    cases t <;> cases t0
    · rfl
    · exact False.elim ((disjoint_left.mp hdisjoint) ht hx)
    · exact False.elim ((disjoint_left.mp hdisjoint) hx ht)
    · rfl
  · rintro rfl
    exact hx

set_option backward.isDefEq.respectTransparency false in
private theorem boundarySphereSumSide_block (A : Bool → Set D.Carrier)
    (hdisjoint : Disjoint (A false) (A true)) (t0 : Bool)
    (hport : range (E2.torusMap 0) ⊆ A t0) (t : Bool)
    {x : (C.withBoundarySum D hC hD).Carrier} (k : Fin 1)
    (hx : x ∈ (boundarySphereP C D hC hD E1 E2 f hrev).gluing.block k) :
    x ∈ boundarySphereSumSide C D A t0 t ↔ t = t0 := by
  rcases hx with hx | hx
  · obtain ⟨z, rfl⟩ := hx
    rfl
  · obtain ⟨z, rfl⟩ := hx
    exact boundarySphereSide_eq_owner D A hdisjoint t0 t (hport (mem_range_self z))

set_option backward.isDefEq.respectTransparency false in
private theorem boundarySphereSumSide_saturated (A : Bool → Set D.Carrier)
    (hdisjoint : Disjoint (A false) (A true)) (t0 : Bool)
    (hport : range (E2.torusMap 0) ⊆ A t0) (t : Bool)
    (x y : (C.withBoundarySum D hC hD).Carrier)
    (hxy : (boundarySphereP C D hC hD E1 E2 f hrev).gluing.rel x y) :
    x ∈ boundarySphereSumSide C D A t0 t ↔ y ∈ boundarySphereSumSide C D A t0 t := by
  rcases hxy with rfl | ⟨k, hx, rfl⟩
  · rfl
  · have hy := (boundarySphereP C D hC hD E1 E2 f hrev).gluing.flip_mem_block hx
    have hxo := boundarySphereSumSide_block C D hC hD E1 E2 f hrev A hdisjoint t0 hport t k hx
    have hyo := boundarySphereSumSide_block C D hC hD E1 E2 f hrev A hdisjoint t0 hport t k hy
    exact hxo.trans hyo.symm

omit [ConnectedSpace C.Carrier] [ConnectedSpace D.Carrier] in
private theorem boundarySphereSumSide_open (A : Bool → Set D.Carrier)
    (hopen : ∀ t, IsOpen (A t)) (t0 t : Bool) :
    IsOpen (boundarySphereSumSide C D A t0 t) := by
  rw [isOpen_sum_iff]
  constructor
  · by_cases ht : t = t0
    · simp [boundarySphereSumSide, ht]
    · simp [boundarySphereSumSide, ht]
  · exact hopen t

omit [ConnectedSpace C.Carrier] [ConnectedSpace D.Carrier] in
private theorem boundarySphereSumSide_disjoint (A : Bool → Set D.Carrier)
    (hdisjoint : Disjoint (A false) (A true)) (t0 : Bool) :
    Disjoint (boundarySphereSumSide C D A t0 false) (boundarySphereSumSide C D A t0 true) := by
  rw [disjoint_left]
  intro x hx hy
  cases x with
  | inl x =>
    change false = t0 at hx
    change true = t0 at hy
    exact Bool.false_ne_true (hx.trans hy.symm)
  | inr x => exact (disjoint_left.mp hdisjoint) hx hy

variable (N : CompactCarrier.{u})
  (e : (boundarySphereP C D hC hD E1 E2 f hrev).QuotientSpace ≃ₜ N.Carrier)

def boundarySphereSide (A : Bool → Set D.Carrier) (t0 t : Bool) : Set N.Carrier :=
  e '' ((boundarySphereP C D hC hD E1 E2 f hrev).quotientMap ''
    boundarySphereSumSide C D A t0 t)

def boundarySphereZero (Z : Set D.Carrier) : Set N.Carrier :=
  e '' ((boundarySphereP C D hC hD E1 E2 f hrev).quotientMap '' (Sum.inr '' Z))

set_option backward.isDefEq.respectTransparency false in
theorem boundarySphereSide_preimage (A : Bool → Set D.Carrier)
    (hdisjoint : Disjoint (A false) (A true)) (t0 : Bool)
    (hport : range (E2.torusMap 0) ⊆ A t0) (t : Bool) :
    (fun x => e ((boundarySphereP C D hC hD E1 E2 f hrev).quotientMap x)) ⁻¹'
      boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 t =
        boundarySphereSumSide C D A t0 t := by
  let P := boundarySphereP C D hC hD E1 E2 f hrev
  ext x
  constructor
  · rintro ⟨q, ⟨y, hy, rfl⟩, heq⟩
    have hrel : P.gluing.rel y x :=
      (Quotient.eq' (s₁ := P.gluing.setoid)).mp (e.injective heq)
    exact (boundarySphereSumSide_saturated C D hC hD E1 E2 f hrev A hdisjoint t0 hport t
      y x hrel).mp hy
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem boundarySphereSide_open (A : Bool → Set D.Carrier)
    (hopen : ∀ t, IsOpen (A t)) (hdisjoint : Disjoint (A false) (A true)) (t0 : Bool)
    (hport : range (E2.torusMap 0) ⊆ A t0) (t : Bool) :
    IsOpen (boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 t) := by
  apply e.isOpenMap
  exact isOpen_quotient_mk_image_of_saturated
    (boundarySphereSumSide_saturated C D hC hD E1 E2 f hrev A hdisjoint t0 hport t)
    (boundarySphereSumSide_open C D A hopen t0 t)

set_option backward.isDefEq.respectTransparency false in
theorem boundarySphereSide_disjoint (A : Bool → Set D.Carrier)
    (hdisjoint : Disjoint (A false) (A true)) (t0 : Bool)
    (hport : range (E2.torusMap 0) ⊆ A t0) :
    Disjoint (boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 false)
      (boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 true) := by
  rw [disjoint_left]
  rintro x ⟨q, ⟨y, hy, rfl⟩, rfl⟩ hx
  have hx' : y ∈ boundarySphereSumSide C D A t0 true :=
    (Set.ext_iff.mp
      (boundarySphereSide_preimage C D hC hD E1 E2 f hrev N e A hdisjoint t0 hport true)
      y).mp hx
  exact (disjoint_left.mp (boundarySphereSumSide_disjoint C D A hdisjoint t0)) hy hx'

set_option backward.isDefEq.respectTransparency false in
theorem boundarySphereSide_connected (A : Bool → Set D.Carrier)
    (hconnected : ∀ t, IsConnected (A t)) (t0 : Bool)
    (hport : range (E2.torusMap 0) ⊆ A t0) (t : Bool) :
    IsConnected (boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 t) := by
  let P := boundarySphereP C D hC hD E1 E2 f hrev
  let l : C.Carrier → P.QuotientSpace := fun x => P.quotientMap (Sum.inl x)
  let r : D.Carrier → P.QuotientSpace := fun x => P.quotientMap (Sum.inr x)
  have hl : Continuous l := P.quotientMap.continuous.comp continuous_inl
  have hr : Continuous r := P.quotientMap.continuous.comp continuous_inr
  apply IsConnected.image _ _ e.continuous.continuousOn
  change IsConnected (P.quotientMap '' boundarySphereSumSide C D A t0 t)
  by_cases ht : t = t0
  · subst t
    have hside : P.quotientMap '' boundarySphereSumSide C D A t0 t0 =
        range l ∪ r '' A t0 := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        cases x with
        | inl x => exact Or.inl (mem_range_self x)
        | inr x => exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨x, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨Sum.inl x, rfl, rfl⟩
        · exact ⟨Sum.inr x, hx, rfl⟩
    rw [hside]
    have he : l (E1.torusMap 0 1) = r (E2.torusMap 0 (f 1)) := by
      apply Quotient.sound
      have hrel := P.gluing.rel_of_mem_left (P.leftParam ⟨0, Nat.one_pos⟩ 1).property
      rw [P.matching_eq] at hrel
      exact hrel
    have hmeet : (range l ∩ r '' A t0).Nonempty :=
      ⟨l (E1.torusMap 0 1), mem_range_self _,
        ⟨E2.torusMap 0 (f 1), hport (mem_range_self _), he.symm⟩⟩
    exact (isConnected_range hl).union hmeet ((hconnected t0).image r hr.continuousOn)
  · have hside : P.quotientMap '' boundarySphereSumSide C D A t0 t = r '' A t := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        cases x with
        | inl x => exact False.elim (ht hx)
        | inr x => exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Sum.inr x, hx, rfl⟩
    rw [hside]
    exact (hconnected t).image r hr.continuousOn

set_option backward.isDefEq.respectTransparency false in
private theorem boundarySphereZero_not_block (Z : Set D.Carrier) (hZ : Z ⊆ D.interior)
    {x : (C.withBoundarySum D hC hD).Carrier} (hx : x ∈ Sum.inr '' Z) (k : Fin 1) :
    x ∉ (boundarySphereP C D hC hD E1 E2 f hrev).gluing.block k := by
  obtain ⟨z, hz, rfl⟩ := hx
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · exact Sum.inl_ne_inr ht
  · have he : E2.torusMap 0 t = z := Sum.inr_injective ht
    have hi : D.model.IsInteriorPoint (E2.torusMap 0 t) := he.symm ▸ hZ hz
    exact (D.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi (E2.boundary_zero 0 t)

set_option backward.isDefEq.respectTransparency false in
theorem boundarySphereZero_preimage (Z : Set D.Carrier) (hZ : Z ⊆ D.interior) :
    (fun x => e ((boundarySphereP C D hC hD E1 E2 f hrev).quotientMap x)) ⁻¹'
      boundarySphereZero C D hC hD E1 E2 f hrev N e Z = Sum.inr '' Z := by
  let P := boundarySphereP C D hC hD E1 E2 f hrev
  ext x
  constructor
  · rintro ⟨q, ⟨y, hy, rfl⟩, heq⟩
    have hrel : P.gluing.rel y x :=
      (Quotient.eq' (s₁ := P.gluing.setoid)).mp (e.injective heq)
    have he := P.gluing.eq_of_rel_of_notMem
      (boundarySphereZero_not_block C D hC hD E1 E2 f hrev Z hZ hy) hrel
    exact he ▸ hy
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem boundarySphereSide_complement (Z : Set D.Carrier) (hZ : Z ⊆ D.interior)
    (A : Bool → Set D.Carrier) (hdisjoint : Disjoint (A false) (A true))
    (hcover : Zᶜ = A false ∪ A true) (t0 : Bool)
    (hport : range (E2.torusMap 0) ⊆ A t0) :
    (boundarySphereZero C D hC hD E1 E2 f hrev N e Z)ᶜ =
      boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 false ∪
        boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 true := by
  let P := boundarySphereP C D hC hD E1 E2 f hrev
  ext q
  obtain ⟨q, rfl⟩ := e.surjective q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have hz : e (P.quotientMap x) ∈
      boundarySphereZero C D hC hD E1 E2 f hrev N e Z ↔ x ∈ Sum.inr '' Z :=
    Set.ext_iff.mp (boundarySphereZero_preimage C D hC hD E1 E2 f hrev N e Z hZ) x
  have ht (t : Bool) :
      e (P.quotientMap x) ∈
        boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 t ↔
          x ∈ boundarySphereSumSide C D A t0 t :=
    Set.ext_iff.mp
      (boundarySphereSide_preimage C D hC hD E1 E2 f hrev N e A hdisjoint t0 hport t) x
  have hsum : x ∉ Sum.inr '' Z ↔
      x ∈ boundarySphereSumSide C D A t0 false ∨ x ∈ boundarySphereSumSide C D A t0 true := by
    cases x with
    | inl x =>
      change (Sum.inl x : C.Carrier ⊕ D.Carrier) ∉ Sum.inr '' Z ↔ false = t0 ∨ true = t0
      constructor
      · intro _
        cases t0 <;> decide
      · intro _
        rintro ⟨y, -, he⟩
        exact Sum.inl_ne_inr he.symm
    | inr x =>
      change (Sum.inr x : C.Carrier ⊕ D.Carrier) ∉ Sum.inr '' Z ↔ x ∈ A false ∨ x ∈ A true
      have hm : (Sum.inr x : C.Carrier ⊕ D.Carrier) ∈ Sum.inr '' Z ↔ x ∈ Z := by
        constructor
        · rintro ⟨y, hy, he⟩
          exact Sum.inr_injective he ▸ hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [hm]
      exact Set.ext_iff.mp hcover x
  exact (not_congr hz).trans (hsum.trans ((ht false).symm.or (ht true).symm))

set_option backward.isDefEq.respectTransparency false in
theorem boundarySphereSide_remaining_owner (A : Bool → Set D.Carrier) (t0 t : Bool)
    (i : Fin n) (hi : range (E2.torusMap i.succ) ⊆ A t) :
    range (fun z => e ((boundarySphereP C D hC hD E1 E2 f hrev).quotientMap
      (Sum.inr (E2.torusMap i.succ z)))) ⊆
        boundarySphereSide C D hC hD E1 E2 f hrev N e A t0 t := by
  rintro x ⟨z, rfl⟩
  exact ⟨_, ⟨Sum.inr (E2.torusMap i.succ z), hi (mem_range_self z), rfl⟩, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end BoundarySphereSides

section SeamFacesSphere

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable (J : Junctions sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) sphereZeroDomains sphereCuspCores
  sphereSlimPieces sphereEdgeBundle sphereCircleBundle)

theorem sphere_nat_card_sphereShared : Nat.card (sphereRowsW J).SphereShared = 1 := by
  have : Unique (sphereRowsW J).SphereShared :=
    { default := ⟨sphereSharedFace, sphereSharedFace_shape⟩
      uniq := fun τ => Subtype.ext (eq_sphereSharedFace τ.1) }
  exact Nat.card_unique

theorem sphere_isEmpty_torusShared : IsEmpty (sphereRowsW J).TorusShared := by
  refine ⟨fun τ => ?_⟩
  have h := τ.2
  change sphereSlimPieces.endShape τ.1.1 = .torus at h
  rw [eq_sphereSharedFace τ.1, sphereSharedFace_shape] at h
  cases h

theorem sphere_sphereSeamCount {V : VertexLayer sphereW}
    {vlink : VertexModelLink (sphereRowsW J) V} {O : PortLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V}
    {circ : CircleRegion sphereW} {S : SeamLayer sphereW V circ}
    {F : FaceLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V S O}
    {N : (sphereRowsW J).SharedFace → TopologicalSpace.Opens sphereW.Carrier}
    (L : SeamFacesLink (sphereRowsW J) V vlink O S F N) : S.sphereSeamCount = 1 := by
  rw [← Nat.card_fin S.sphereSeamCount, Nat.card_congr L.sphereEquiv]
  exact sphere_nat_card_sphereShared J

theorem sphere_torusSeamCount {V : VertexLayer sphereW}
    {vlink : VertexModelLink (sphereRowsW J) V} {O : PortLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V}
    {circ : CircleRegion sphereW} {S : SeamLayer sphereW V circ}
    {F : FaceLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V S O}
    {N : (sphereRowsW J).SharedFace → TopologicalSpace.Opens sphereW.Carrier}
    (L : SeamFacesLink (sphereRowsW J) V vlink O S F N) : S.torusSeamCount = 0 := by
  have := sphere_isEmpty_torusShared J
  rw [← Nat.card_fin S.torusSeamCount, Nat.card_congr L.torusEquiv]
  exact Nat.card_of_isEmpty

theorem sphere_exists_seams_faces (circ : CircleRegion sphereW) :
    ∃ (N : (sphereRowsW J).SharedFace → TopologicalSpace.Opens sphereW.Carrier)
      (_ : SharedSafe (sphereRowsW J) N) (V : VertexLayer sphereW)
      (vlink : VertexModelLink (sphereRowsW J) V)
      (O : PortLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V) (_ : PortModelLink _ vlink O)
      (S : SeamLayer sphereW V circ) (F : FaceLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V S O),
      Nonempty (SeamFacesLink (sphereRowsW J) V vlink O S F N) ∧ S.sphereSeamCount = 1 ∧
        S.torusSeamCount = 0 := by
  obtain ⟨N, hN⟩ := exists_sharedSafe (sphereRowsW J)
  obtain ⟨V, ⟨vlink⟩⟩ := exists_vertexLayer (sphereRowsW J)
  obtain ⟨O, olink⟩ := exists_portLayer (sphereRowsW J) V vlink
  obtain ⟨S, F, ⟨L⟩⟩ := exists_seams_faces (sphereRowsW J) V vlink circ O olink N hN
  exact ⟨N, hN, V, vlink, O, olink, S, F, ⟨L⟩, sphere_sphereSeamCount J L,
    sphere_torusSeamCount J L⟩

theorem sphere_seam_zeroSlice {V : VertexLayer sphereW}
    {vlink : VertexModelLink (sphereRowsW J) V} {O : PortLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V}
    {circ : CircleRegion sphereW} {S : SeamLayer sphereW V circ}
    {F : FaceLayer sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) V S O}
    {N : (sphereRowsW J).SharedFace → TopologicalSpace.Opens sphereW.Carrier}
    (L : SeamFacesLink (sphereRowsW J) V vlink O S F N) (c : Fin S.sphereSeamCount) :
    (range fun z => (S.sphereSeam c).collar (z, 0)) = {x | sphereHeight x = -15 / 17} := by
  rw [L.sphere_slim c]
  change sphereSlimPieces.endSet (L.sphereEquiv c).1.1 = _
  rw [eq_sphereSharedFace (L.sphereEquiv c).1]
  exact sphereSharedFace_set

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
end
end SeamFacesSphere


set_option autoImplicit false

noncomputable section

open Set Function Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.TorusPairing
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

set_option backward.isDefEq.respectTransparency false in
private theorem cappingCollarPullback_comp {C Q : CompactCarrier.{u}}
    (l : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (r : PartialDiffeomorph halfCollarModel Q.model
      (Torus × EuclideanHalfSpace 1) Q.Carrier ∞)
    (hl : l.source = halfCollarSource) (hr : r.source = halfCollarSource)
    (f : C.Carrier → Q.Carrier) (hf : ContMDiff C.model Q.model ∞ f)
    (he : ∀ p ∈ halfCollarSource, r p = f (l p))
    (p0 : surgeryHalfDomain)
    (hpos : ∃ A : TangentSpace C.model (l p0.val) ≃ₗ[ℝ]
        TangentSpace Q.model (f (l p0.val)),
      (∀ v, A v = mfderiv C.model Q.model f (l p0.val) v) ∧
        Orientation.map (Fin 3) A (C.orientation.orientation (l p0.val)) =
          Q.orientation.orientation (f (l p0.val))) :
    ∀ p (hp : p ∈ halfCollarSource),
      Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv l (hl.symm ▸ hp)).symm
        (C.orientation.orientation (l p)) =
      Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv r (hr.symm ▸ hp)).symm
        (Q.orientation.orientation (r p)) :=
  DifferentialGeometry.Topology.Manifold.boundary_orientation_eq_of_orientation_preserving_comp
    l r hl hr f p0 (hf.mdifferentiableAt (by simp)) he hpos

def cappingMatchedCollar {C : CompactCarrier.{u}}
    (l : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞ :=
  (f.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)).toPartialDiffeomorph.trans l

private theorem cappingMatchedCollar_source {C : CompactCarrier.{u}}
    (l : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞) (hl : l.source = halfCollarSource)
    (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    (cappingMatchedCollar l f).source = halfCollarSource := by
  ext p
  change (p ∈ univ ∧ (f p.1, p.2) ∈ l.source) ↔ p ∈ halfCollarSource
  rw [hl]
  simp only [mem_univ, true_and]
  rfl

private def cappingHalfPoint : surgeryHalfDomain :=
  ⟨(torusBase, halfSpacePoint (1 / 2) (by norm_num)), by
    change (1 / 2 : ℝ) < 1
    norm_num⟩

private theorem cappingHalfPoint_interior : halfCollarModel.IsInteriorPoint cappingHalfPoint.val :=
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.halfCollarModel_isInteriorPoint (by change (0 : ℝ) < 1 / 2; norm_num)

private theorem cappingSumLeft_pullback
    (C D : CompactCarrier.{u}) (hC : C.kind = .withBoundary) (hD : D.kind = .withBoundary)
    [Nonempty C.Carrier]
    (l : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞) (hl : l.source = halfCollarSource)
    (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
    Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv l (hl.symm ▸ hp)).symm
      (C.orientation.orientation (l p)) =
    Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv
      (l.trans (withBoundarySumLeft C D hC hD)) (by
        change p ∈ l.source ∧ l p ∈ (withBoundarySumLeft C D hC hD).source
        exact ⟨hl.symm ▸ hp, (withBoundarySumLeft_source C D hC hD).symm ▸ mem_univ _⟩)).symm
      ((withBoundarySum C D hC hD).orientation.orientation
        ((l.trans (withBoundarySumLeft C D hC hD)) p)) := by
  have hs : (l.trans (withBoundarySumLeft C D hC hD)).source = halfCollarSource := by
    ext q
    change (q ∈ l.source ∧ l q ∈ (withBoundarySumLeft C D hC hD).source) ↔ _
    rw [hl, withBoundarySumLeft_source]
    simp
  apply cappingCollarPullback_comp l (l.trans (withBoundarySumLeft C D hC hD)) hl hs
    (withBoundarySumLeft C D hC hD) ?_ (fun q hq => rfl) cappingHalfPoint
    (withBoundarySumLeft_positive C D hC hD _) p hp
  rw [← contMDiffOn_univ, ← withBoundarySumLeft_source C D hC hD]
  exact (withBoundarySumLeft C D hC hD).contMDiffOn

private theorem cappingSumRight_pullback
    (C D : CompactCarrier.{u}) (hC : C.kind = .withBoundary) (hD : D.kind = .withBoundary)
    [Nonempty D.Carrier]
    (l : PartialDiffeomorph halfCollarModel D.model
      (Torus × EuclideanHalfSpace 1) D.Carrier ∞) (hl : l.source = halfCollarSource)
    (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
    Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv l (hl.symm ▸ hp)).symm
      (D.orientation.orientation (l p)) =
    Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv
      (l.trans (withBoundarySumRight C D hC hD)) (by
        change p ∈ l.source ∧ l p ∈ (withBoundarySumRight C D hC hD).source
        exact ⟨hl.symm ▸ hp, (withBoundarySumRight_source C D hC hD).symm ▸ mem_univ _⟩)).symm
      ((withBoundarySum C D hC hD).orientation.orientation
        ((l.trans (withBoundarySumRight C D hC hD)) p)) := by
  have hs : (l.trans (withBoundarySumRight C D hC hD)).source = halfCollarSource := by
    ext q
    change (q ∈ l.source ∧ l q ∈ (withBoundarySumRight C D hC hD).source) ↔ _
    rw [hl, withBoundarySumRight_source]
    simp
  apply cappingCollarPullback_comp l (l.trans (withBoundarySumRight C D hC hD)) hl hs
    (withBoundarySumRight C D hC hD) ?_ (fun q hq => rfl) cappingHalfPoint
    (withBoundarySumRight_positive C D hC hD _) p hp
  rw [← contMDiffOn_univ, ← withBoundarySumRight_source C D hC hD]
  exact (withBoundarySumRight C D hC hD).contMDiffOn

set_option backward.isDefEq.respectTransparency false in
private theorem cappingReversing_iff {C : CompactCarrier.{u}}
    {l r : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞}
    (hl : l.source = halfCollarSource) (hr : r.source = halfCollarSource) :
    ReversesBoundaryOrientation C l r ↔ ∀ t : Torus,
      Orientation.map (Fin 3)
        (Manifold.carrierSurgeryPatchTangentEquiv l (hl.symm ▸ zero_mem_halfCollarSource t)).symm
        (C.orientation.orientation (l (t, halfZero))) =
      -Orientation.map (Fin 3)
        (Manifold.carrierSurgeryPatchTangentEquiv r (hr.symm ▸ zero_mem_halfCollarSource t)).symm
        (C.orientation.orientation (r (t, halfZero))) := by
  constructor
  · intro h t
    obtain ⟨L, R, hL, hR, hO⟩ := h t
    have heL : L = Manifold.carrierSurgeryPatchTangentEquiv l
        (hl.symm ▸ zero_mem_halfCollarSource t) :=
      LinearEquiv.ext fun v => (hL v).trans
        (Manifold.carrierSurgeryPatchTangentEquiv_apply l
          (hl.symm ▸ zero_mem_halfCollarSource t) v).symm
    have heR : R = Manifold.carrierSurgeryPatchTangentEquiv r
        (hr.symm ▸ zero_mem_halfCollarSource t) :=
      LinearEquiv.ext fun v => (hR v).trans
        (Manifold.carrierSurgeryPatchTangentEquiv_apply r
          (hr.symm ▸ zero_mem_halfCollarSource t) v).symm
    rw [heL, heR] at hO
    exact hO
  · intro h t
    exact ⟨Manifold.carrierSurgeryPatchTangentEquiv l (hl.symm ▸ zero_mem_halfCollarSource t),
      Manifold.carrierSurgeryPatchTangentEquiv r (hr.symm ▸ zero_mem_halfCollarSource t),
      fun v => Manifold.carrierSurgeryPatchTangentEquiv_apply l
        (hl.symm ▸ zero_mem_halfCollarSource t) v,
      fun v => Manifold.carrierSurgeryPatchTangentEquiv_apply r
        (hr.symm ▸ zero_mem_halfCollarSource t) v,
      h t⟩

private theorem cappingCastCollar {C : CompactCarrier.{u}} {n m : ℕ}
    (hn : n = m) (E : Geometrization.GraphPresentation.BoundaryTori C n) (i : Fin m) :
    (hn ▸ E).collar i = E.collar (Fin.cast hn.symm i) := by
  cases hn
  rfl

namespace RelativeSphereCapping

variable {C Q : CompactCarrier.{u}} {B : MixedBoundaryCertificate C}
    (K : RelativeSphereCapping C Q B)

private theorem cappingRetainedMatched_pullback (i : Fin B.torusCount)
    (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
    Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv
      (cappingMatchedCollar (B.tori.collar i) f)
      ((cappingMatchedCollar_source _ (B.tori.source_eq i) f).symm ▸ hp)).symm
      (C.orientation.orientation (cappingMatchedCollar (B.tori.collar i) f p)) =
    Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv
      (cappingMatchedCollar (K.retained.collar i) f)
      ((cappingMatchedCollar_source _ (K.retained.source_eq i) f).symm ▸ hp)).symm
      (Q.orientation.orientation (cappingMatchedCollar (K.retained.collar i) f p)) := by
  let l := cappingMatchedCollar (B.tori.collar i) f
  let r := cappingMatchedCollar (K.retained.collar i) f
  have hl : l.source = halfCollarSource := cappingMatchedCollar_source _ (B.tori.source_eq i) f
  have hr : r.source = halfCollarSource := cappingMatchedCollar_source _ (K.retained.source_eq i) f
  have he : ∀ q ∈ halfCollarSource, r q = K.core (l q) := by
    intro q hq
    exact K.retained_collar i (f q.1, q.2) hq
  have hi : C.model.IsInteriorPoint (l cappingHalfPoint.val) :=
    ((l.isLocalDiffeomorphAt halfCollarModel C.model ∞
      (hl.symm ▸ (show cappingHalfPoint.val ∈ halfCollarSource from
        cappingHalfPoint.property))).isInteriorPoint_iff (by simp)).mp cappingHalfPoint_interior
  obtain ⟨hb, hO⟩ := K.core_positive _ hi
  apply cappingCollarPullback_comp l r hl hr K.core K.core_embedding.contMDiff he
    cappingHalfPoint ?_ p hp
  exact ⟨LinearEquiv.ofBijective (mfderiv C.model Q.model K.core
    (l cappingHalfPoint.val)).toLinearMap hb, fun v => rfl, hO⟩

variable (C1 C2 Q2 : CompactCarrier.{u})
  (hC1 : C1.kind = .withBoundary) (hC2 : C2.kind = .withBoundary)
  (hQ2 : Q2.kind = .withBoundary)
  [Nonempty C1.Carrier] [Nonempty C2.Carrier] [Nonempty Q2.Carrier]
  (B : MixedBoundaryCertificate C2) (ht : B.torusCount = 1)
  (K : RelativeSphereCapping C2 Q2 B) (E1 : Geometrization.GraphPresentation.BoundaryTori C1 1)
  (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)

set_option backward.isDefEq.respectTransparency false in
theorem boundaryCapping_reverses
    (hrev0 : ReversesBoundaryOrientation (withBoundarySum C1 C2 hC1 hC2)
      (boundaryPortLeftCollar C1 C2 hC1 hC2 E1)
      (fun p => boundaryPortRightCollar C1 C2 hC1 hC2 (boundaryCappingTori C2 B ht) 0
        (f p.1, p.2))) :
    ReversesBoundaryOrientation (withBoundarySum C1 Q2 hC1 hQ2)
      (boundaryPortLeftCollar C1 Q2 hC1 hQ2 E1)
      (fun p => boundaryPortRightCollar C1 Q2 hC1 hQ2
        (boundaryCappingRetained C2 Q2 B ht K) 0 (f p.1, p.2)) := by
  let l := E1.collar 0
  let r0 := cappingMatchedCollar ((boundaryCappingTori C2 B ht).collar 0) f
  let r1 := cappingMatchedCollar ((boundaryCappingRetained C2 Q2 B ht K).collar 0) f
  let L0 := l.trans (withBoundarySumLeft C1 C2 hC1 hC2)
  let L1 := l.trans (withBoundarySumLeft C1 Q2 hC1 hQ2)
  let R0 := r0.trans (withBoundarySumRight C1 C2 hC1 hC2)
  let R1 := r1.trans (withBoundarySumRight C1 Q2 hC1 hQ2)
  have hl : l.source = halfCollarSource := E1.source_eq 0
  have hr0 : r0.source = halfCollarSource :=
    cappingMatchedCollar_source _ ((boundaryCappingTori C2 B ht).source_eq 0) f
  have hr1 : r1.source = halfCollarSource :=
    cappingMatchedCollar_source _ ((boundaryCappingRetained C2 Q2 B ht K).source_eq 0) f
  have hL0 : L0.source = halfCollarSource :=
    boundaryPortLeftCollar_source C1 C2 hC1 hC2 E1
  have hL1 : L1.source = halfCollarSource :=
    boundaryPortLeftCollar_source C1 Q2 hC1 hQ2 E1
  have hR0 : R0.source = halfCollarSource := by
    ext p
    change (p ∈ r0.source ∧ r0 p ∈ (withBoundarySumRight C1 C2 hC1 hC2).source) ↔ _
    rw [hr0, withBoundarySumRight_source]
    simp
  have hR1 : R1.source = halfCollarSource := by
    ext p
    change (p ∈ r1.source ∧ r1 p ∈ (withBoundarySumRight C1 Q2 hC1 hQ2).source) ↔ _
    rw [hr1, withBoundarySumRight_source]
    simp
  have hold : ReversesBoundaryOrientation (withBoundarySum C1 C2 hC1 hC2) L0 R0 := hrev0
  change ReversesBoundaryOrientation (withBoundarySum C1 Q2 hC1 hQ2) L1 R1
  apply (cappingReversing_iff (l := L1) (r := R1) hL1 hR1).mpr
  intro t
  have hp := zero_mem_halfCollarSource t
  have hleft0 := cappingSumLeft_pullback C1 C2 hC1 hC2 l hl (t, halfZero) hp
  have hleft1 := cappingSumLeft_pullback C1 Q2 hC1 hQ2 l hl (t, halfZero) hp
  have hright0 := cappingSumRight_pullback C1 C2 hC1 hC2 r0 hr0 (t, halfZero) hp
  have hright1 := cappingSumRight_pullback C1 Q2 hC1 hQ2 r1 hr1 (t, halfZero) hp
  have hcore := cappingRetainedMatched_pullback K (Fin.cast ht.symm 0) f (t, halfZero) hp
  have he0 : (boundaryCappingTori C2 B ht).collar 0 = B.tori.collar (Fin.cast ht.symm 0) :=
    cappingCastCollar ht B.tori 0
  have he1 : (boundaryCappingRetained C2 Q2 B ht K).collar 0 =
      K.retained.collar (Fin.cast ht.symm 0) := cappingCastCollar ht K.retained 0
  have hc : Orientation.map (Fin 3)
      (Manifold.carrierSurgeryPatchTangentEquiv r0 (hr0.symm ▸ hp)).symm
      (C2.orientation.orientation (r0 (t, halfZero))) =
      Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv r1 (hr1.symm ▸ hp)).symm
        (Q2.orientation.orientation (r1 (t, halfZero))) := by
    dsimp only [r0, r1]
    convert hcore using 1
    · simp only [he0]
      congr 1
      congr 1
      exact congrArg (fun q => q (f t, halfZero)) he0
    · simp only [he1]
      congr 1
      congr 1
      exact congrArg (fun q => q (f t, halfZero)) he1
  have h := (cappingReversing_iff (l := L0) (r := R0) hL0 hR0).mp hold t
  exact hleft1.symm.trans (hleft0.trans (h.trans
    (congrArg Neg.neg (hright0.symm.trans (hc.trans hright1)))))

def boundaryCappingCorePunctureOfReverses
    (hrev0 : ReversesBoundaryOrientation (withBoundarySum C1 C2 hC1 hC2)
      (boundaryPortLeftCollar C1 C2 hC1 hC2 E1)
      (fun p => boundaryPortRightCollar C1 C2 hC1 hC2 (boundaryCappingTori C2 B ht) 0
        (f p.1, p.2))) :
    (boundaryCappingUncappedPairing C1 C2 hC1 hC2 B ht E1 f hrev0).QuotientSpace ≃ₜ
      ↥(boundaryCappingOpenCaps C1 C2 Q2 hC1 hQ2 B ht K E1 f
        (boundaryCapping_reverses C1 C2 Q2 hC1 hC2 hQ2 B ht K E1 f hrev0))ᶜ :=
  boundaryCappingCorePunctureHomeomorph C1 C2 Q2 hC1 hC2 hQ2 B ht K E1 f hrev0
    (boundaryCapping_reverses C1 C2 Q2 hC1 hC2 hQ2 B ht K E1 f hrev0)

end RelativeSphereCapping
end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
