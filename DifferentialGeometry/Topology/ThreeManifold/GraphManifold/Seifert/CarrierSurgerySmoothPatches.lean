module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CarrierSurgerySeam
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusPairing
public import DifferentialGeometry.Topology.Quotient.OpenEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.CarrierComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing

variable {C : CompactCarrier.{u}}

private theorem surgeryCore_mem_sideTarget (P : TorusPairing C) (j : Fin P.count)
    {x : C.Carrier} (hx : x ∈ P.gluing.block j) :
    x ∈ (P.leftCollar j).target ∪ (P.rightCollar j).target := by
  rcases hx with hx | hx
  · left
    rw [← P.range_leftCollar_halfZero] at hx
    obtain ⟨t, rfl⟩ := hx
    apply (P.leftCollar j).map_source'
    rw [P.left_source]
    exact zero_mem_halfCollarSource t
  · right
    rw [← P.range_rightCollar_halfZero] at hx
    obtain ⟨t, rfl⟩ := hx
    apply (P.rightCollar j).map_source'
    rw [P.right_source]
    exact zero_mem_halfCollarSource t

private theorem surgeryExternal_target_avoids (P : TorusPairing C) {n : ℕ}
    (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) {x : C.Carrier} (hx : x ∈ (E.collar i).target) (j : Fin P.count) :
    x ∉ P.gluing.block j := by
  intro hj
  rcases P.surgeryCore_mem_sideTarget j hj with hl | hr
  · exact (he i (.inl j)).le_bot ⟨hx, hl⟩
  · exact (he i (.inr j)).le_bot ⟨hx, hr⟩

def surgeryExternalPatch (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) : OpenPartialHomeomorph C.Carrier P.QuotientSpace := by
  let U : TopologicalSpace.Opens C.Carrier := ⟨(E.collar i).target, (E.collar i).open_target⟩
  have hu : Nonempty U := ⟨⟨E.collar i (1, halfZero), (E.collar i).map_source' (by
    rw [E.source_eq]
    exact zero_mem_halfCollarSource 1)⟩⟩
  let q : U → P.QuotientSpace := fun x => P.quotientMap x.val
  letI := hu
  exact (U.openPartialHomeomorphSubtypeCoe hu).symm.trans
    ((isOpenEmbedding_quotientMap_restrict_of_notMem_blocks (r := P.gluing.setoid)
        (B := P.gluing.block) P.quotientMap (by
          have h : Topology.IsQuotientMap (Quotient.mk P.gluing.setoid) :=
            isQuotientMap_quotient_mk'
          simpa [TorusPairing.quotientMap] using h)
        (fun x y => Quotient.eq'')
        (by
          intro x y hxy
          rcases hxy with rfl | ⟨j, hx, hy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨j, hx, by rw [hy]; exact P.gluing.flip_mem_block hx⟩)
        U.isOpen (by
          intro x hx j
          exact P.surgeryExternal_target_avoids E he i hx j)).toOpenPartialHomeomorph q)

theorem surgeryExternalPatch_source (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) : (P.surgeryExternalPatch E he i).source = (E.collar i).target := by
  simp [surgeryExternalPatch]

theorem surgeryExternalPatch_apply (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) {x : C.Carrier} (hx : x ∈ (E.collar i).target) :
    P.surgeryExternalPatch E he i x = P.quotientMap x := by
  let U : TopologicalSpace.Opens C.Carrier := ⟨(E.collar i).target, (E.collar i).open_target⟩
  have hu : Nonempty U := ⟨⟨E.collar i (1, halfZero), (E.collar i).map_source' (by
    rw [E.source_eq]
    exact zero_mem_halfCollarSource 1)⟩⟩
  let a := U.openPartialHomeomorphSubtypeCoe hu
  have hxa : x ∈ a.target := by
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hx
  have ha : (a.symm x).val = x := a.right_inv hxa
  change P.quotientMap (a.symm x).val = P.quotientMap x
  exact congrArg P.quotientMap ha

def surgeryExternalCollar (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) : OpenPartialHomeomorph (Torus × EuclideanHalfSpace 1) P.QuotientSpace :=
  (E.collar i).toOpenPartialHomeomorph.trans (P.surgeryExternalPatch E he i)

theorem surgeryExternalCollar_source (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) : (P.surgeryExternalCollar E he i).source = halfCollarSource := by
  rw [surgeryExternalCollar, OpenPartialHomeomorph.trans_source, P.surgeryExternalPatch_source]
  ext p
  constructor
  · intro hp
    exact (E.source_eq i) ▸ hp.1
  · intro hp
    have hs : p ∈ (E.collar i).source := (E.source_eq i).symm ▸ hp
    exact ⟨hs, (E.collar i).map_source' hs⟩

theorem surgeryExternalCollar_apply (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    P.surgeryExternalCollar E he i p = P.quotientMap (E.collar i p) :=
  P.surgeryExternalPatch_apply E he i ((E.collar i).map_source' ((E.source_eq i).symm ▸ hp))

def surgeryInteriorPatch (P : TorusPairing C) (D : C.Components)
    (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier) :
    OpenPartialHomeomorph C.Carrier P.QuotientSpace := by
  have hu := D.interior_nonempty
  let q : C.interior → P.QuotientSpace := fun x => P.quotientMap x.val
  letI := hu
  exact (C.interior.openPartialHomeomorphSubtypeCoe hu).symm.trans
    ((isOpenEmbedding_quotientMap_restrict_of_notMem_blocks (r := P.gluing.setoid)
        (B := P.gluing.block) P.quotientMap (by
          have h : Topology.IsQuotientMap (Quotient.mk P.gluing.setoid) :=
            isQuotientMap_quotient_mk'
          simpa [TorusPairing.quotientMap] using h)
        (fun x y => Quotient.eq'')
        (by
          intro x y hxy
          rcases hxy with rfl | ⟨j, hx, hy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨j, hx, by rw [hy]; exact P.gluing.flip_mem_block hx⟩)
        C.interior.isOpen (by
          intro x hx j hj
          exact C.model.disjoint_interior_boundary.le_bot
            ⟨hx, hb (mem_iUnion.mpr ⟨j, hj⟩)⟩)).toOpenPartialHomeomorph q)

theorem surgeryInteriorPatch_source (P : TorusPairing C) (D : C.Components)
    (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier) :
    (P.surgeryInteriorPatch D hb).source = C.interior := by
  simp [surgeryInteriorPatch]

theorem surgeryInteriorPatch_apply (P : TorusPairing C) (D : C.Components)
    (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier)
    {x : C.Carrier} (hx : x ∈ C.interior) :
    P.surgeryInteriorPatch D hb x = P.quotientMap x := by
  let a := C.interior.openPartialHomeomorphSubtypeCoe (D.interior_nonempty)
  have hxa : x ∈ a.target := by
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hx
  have ha : (a.symm x).val = x := a.right_inv hxa
  change P.quotientMap (a.symm x).val = P.quotientMap x
  exact congrArg P.quotientMap ha

theorem surgeryInteriorPatch_target (P : TorusPairing C) (D : C.Components)
    (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier) :
    (P.surgeryInteriorPatch D hb).target = P.quotientMap '' C.interior := by
  rw [← (P.surgeryInteriorPatch D hb).image_source_eq_target, P.surgeryInteriorPatch_source]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (P.surgeryInteriorPatch_apply D hb hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, P.surgeryInteriorPatch_apply D hb hx⟩

theorem surgeryExternalCollar_target (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) : (P.surgeryExternalCollar E he i).target =
      P.quotientMap '' (E.collar i).target := by
  rw [← (P.surgeryExternalCollar E he i).image_source_eq_target,
    P.surgeryExternalCollar_source]
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨E.collar i p, (E.collar i).map_source' ((E.source_eq i).symm ▸ hp), ?_⟩
    exact (P.surgeryExternalCollar_apply E he i hp).symm
  · rintro ⟨x, hx, rfl⟩
    let p := (E.collar i).symm x
    have hp : p ∈ halfCollarSource := (E.source_eq i) ▸ (E.collar i).map_target' hx
    refine ⟨p, hp, ?_⟩
    rw [P.surgeryExternalCollar_apply E he i hp]
    exact congrArg P.quotientMap ((E.collar i).right_inv' hx)

theorem surgeryCoreBoundarySubset (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (hb : C.model.boundary C.Carrier = (⋃ j, P.gluing.block j) ∪ E.image) :
    (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier := by
  rw [hb]
  exact subset_union_left

theorem surgeryPatches_cover (P : TorusPairing C) (D : C.Components) {n : ℕ}
    (E : BoundaryTori C n)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (hb : C.model.boundary C.Carrier = (⋃ j, P.gluing.block j) ∪ E.image)
    (q : P.QuotientSpace) :
    q ∈ (P.surgeryInteriorPatch D (P.surgeryCoreBoundarySubset E hb)).target ∨
      (∃ j, q ∈ (P.surgerySignedSeam hd j).target) ∨
      ∃ i, q ∈ (P.surgeryExternalCollar E he i).target := by
  induction q using Quotient.inductionOn with
  | h x =>
    by_cases hx : x ∈ C.interior
    · left
      rw [P.surgeryInteriorPatch_target]
      exact ⟨x, hx, rfl⟩
    · have hxb : x ∈ C.model.boundary C.Carrier :=
        (C.model.isBoundaryPoint_iff_not_isInteriorPoint x).mpr hx
      rw [hb] at hxb
      rcases hxb with hj | hi
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hj
        right
        left
        refine ⟨j, ?_⟩
        rw [P.surgerySignedSeam_target, P.surgerySeamMap_range]
        exact ⟨x, P.surgeryCore_mem_sideTarget j hj, rfl⟩
      · obtain ⟨i, t, ht⟩ := mem_iUnion.mp hi
        right
        right
        refine ⟨i, ?_⟩
        rw [P.surgeryExternalCollar_target]
        refine ⟨x, ?_, rfl⟩
        rw [← ht]
        exact (E.collar i).map_source' ((E.source_eq i).symm ▸ zero_mem_halfCollarSource t)

theorem surgerySignedSeam_symm_quotientMap (P : TorusPairing C)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (j : Fin P.count) {x : C.Carrier}
    (hx : x ∈ (P.leftCollar j).target ∪ (P.rightCollar j).target) :
    (P.surgerySignedSeam hd j).symm (P.quotientMap x) =
      P.surgerySeamInverseCoordinates j x := by
  have hs := P.surgerySeamInverseCoordinates_mem j hx
  have hf : P.surgerySignedSeam hd j (P.surgerySeamInverseCoordinates j x) =
      P.quotientMap x := (P.surgerySignedSeam_apply hd j _ hs).trans
        (P.surgerySeamInverseCoordinates_fold j hx)
  rw [← hf]
  exact (P.surgerySignedSeam hd j).left_inv ((P.surgerySignedSeam_source hd j).symm ▸ hs)

theorem surgerySeamInverseCoordinates_contMDiffOn (P : TorusPairing C)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (j : Fin P.count) : ContMDiffOn C.model signedCollarModel ∞
      (P.surgerySeamInverseCoordinates j) ((P.leftCollar j).target ∪ (P.rightCollar j).target) := by
  classical
  intro x hx
  rcases hx with hx | hx
  · have hc := (P.leftCollar j).contMDiffOn_invFun.contMDiffAt
      ((P.leftCollar j).open_target.mem_nhds hx)
    have hs : ContMDiffAt C.model signedCollarModel ∞
        (fun y => (((P.leftCollar j).symm y).1, -((P.leftCollar j).symm y).2.1 0)) x :=
      hc.fst.prodMk ((contMDiff_halfSpaceOneCoordinate.contMDiffAt.comp x hc.snd).neg)
    apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(P.leftCollar j).open_target.mem_nhds hx] with y hy
    simp only [surgerySeamInverseCoordinates, hy, ↓reduceIte]
  · have hc := (P.rightCollar j).contMDiffOn_invFun.contMDiffAt
      ((P.rightCollar j).open_target.mem_nhds hx)
    have hs : ContMDiffAt C.model signedCollarModel ∞
        (fun y => ((P.matching j).symm ((P.rightCollar j).symm y).1,
          ((P.rightCollar j).symm y).2.1 0)) x :=
      ((P.matching j).symm.contMDiff.contMDiffAt.comp x hc.fst).prodMk
        (contMDiff_halfSpaceOneCoordinate.contMDiffAt.comp x hc.snd)
    apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(P.rightCollar j).open_target.mem_nhds hx] with y hy
    have hyl : y ∉ (P.leftCollar j).target := fun hl =>
      (hd (Sum.inl_ne_inr : Sum.inl j ≠ Sum.inr j)).le_bot ⟨hl, hy⟩
    simp only [surgerySeamInverseCoordinates, hyl, ↓reduceIte]

theorem contMDiffOn_surgerySignedSeam_symm_quotientMap (P : TorusPairing C)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (j : Fin P.count) : ContMDiffOn C.model signedCollarModel ∞
      (fun x => (P.surgerySignedSeam hd j).symm (P.quotientMap x))
      ((P.leftCollar j).target ∪ (P.rightCollar j).target) :=
  (P.surgerySeamInverseCoordinates_contMDiffOn hd j).congr
    (fun x hx => P.surgerySignedSeam_symm_quotientMap hd j (x := x) hx)

theorem surgeryInteriorPatch_symm_quotientMap (P : TorusPairing C) (D : C.Components)
    (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier)
    {x : C.Carrier} (hx : x ∈ C.interior) :
    (P.surgeryInteriorPatch D hb).symm (P.quotientMap x) = x := by
  rw [← P.surgeryInteriorPatch_apply D hb hx]
  exact (P.surgeryInteriorPatch D hb).left_inv ((P.surgeryInteriorPatch_source D hb).symm ▸ hx)

theorem contMDiffOn_surgeryInteriorPatch_symm_quotientMap (P : TorusPairing C)
    (D : C.Components) (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier) :
    ContMDiffOn C.model C.model ∞
      (fun x => (P.surgeryInteriorPatch D hb).symm (P.quotientMap x)) C.interior :=
  contMDiffOn_id.congr (fun x hx => P.surgeryInteriorPatch_symm_quotientMap D hb (x := x) hx)

theorem surgeryExternalPatch_symm_quotientMap (P : TorusPairing C) {n : ℕ}
    (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) {x : C.Carrier} (hx : x ∈ (E.collar i).target) :
    (P.surgeryExternalPatch E he i).symm (P.quotientMap x) = x := by
  rw [← P.surgeryExternalPatch_apply E he i hx]
  exact (P.surgeryExternalPatch E he i).left_inv
    ((P.surgeryExternalPatch_source E he i).symm ▸ hx)

theorem contMDiffOn_surgeryExternalPatch_symm_quotientMap (P : TorusPairing C) {n : ℕ}
    (E : BoundaryTori C n)
    (he : ∀ i j, Disjoint (E.collar i).target (P.surgerySideCollar j).target)
    (i : Fin n) : ContMDiffOn C.model C.model ∞
      (fun x => (P.surgeryExternalPatch E he i).symm (P.quotientMap x)) (E.collar i).target :=
  contMDiffOn_id.congr (fun x hx => P.surgeryExternalPatch_symm_quotientMap E he i (x := x) hx)

theorem surgeryInteriorPatch_preimage_target (P : TorusPairing C) (D : C.Components)
    (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier) :
    P.quotientMap ⁻¹' (P.surgeryInteriorPatch D hb).target = C.interior := by
  rw [P.surgeryInteriorPatch_target]
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    have he : y = x := P.gluing.eq_of_rel_of_notMem (by
      intro j hj
      exact C.model.disjoint_interior_boundary.le_bot
        ⟨hy, hb (mem_iUnion.mpr ⟨j, hj⟩)⟩) (((Quotient.eq' (s₁ := P.gluing.setoid)).mp hyx))
    exact he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem contMDiffOn_surgeryInteriorPatch_trans_seam_symm (P : TorusPairing C)
    (D : C.Components) (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (j : Fin P.count) : ContMDiffOn C.model signedCollarModel ∞
      ((P.surgeryInteriorPatch D hb).trans (P.surgerySignedSeam hd j).symm)
      ((P.surgeryInteriorPatch D hb).trans (P.surgerySignedSeam hd j).symm).source := by
  have hsub : ((P.surgeryInteriorPatch D hb).trans (P.surgerySignedSeam hd j).symm).source ⊆
      (P.leftCollar j).target ∪ (P.rightCollar j).target := by
    intro x hx
    have hxi : x ∈ C.interior := (P.surgeryInteriorPatch_source D hb).subset hx.1
    have hq : P.quotientMap x ∈ range (P.surgerySeamMap j) := by
      have hh := hx.2
      change P.surgeryInteriorPatch D hb x ∈ (P.surgerySignedSeam hd j).target at hh
      rwa [P.surgerySignedSeam_target, P.surgeryInteriorPatch_apply D hb hxi] at hh
    exact (P.surgerySeamMap_preimage_range hd j).subset hq
  apply ((P.surgerySeamInverseCoordinates_contMDiffOn hd j).mono hsub).congr
  intro x hx
  have hxi : x ∈ C.interior := (P.surgeryInteriorPatch_source D hb).subset hx.1
  change (P.surgerySignedSeam hd j).symm (P.surgeryInteriorPatch D hb x) =
    P.surgerySeamInverseCoordinates j x
  rw [P.surgeryInteriorPatch_apply D hb hxi]
  exact P.surgerySignedSeam_symm_quotientMap hd j (hsub hx)

theorem surgerySeamInteriorTransition_height_ne_zero (P : TorusPairing C)
    (D : C.Components) (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (j : Fin P.count) {p : Torus × ℝ}
    (hp : p ∈ ((P.surgerySignedSeam hd j).trans (P.surgeryInteriorPatch D hb).symm).source) :
    p.2 ≠ 0 := by
  intro hz
  have hq := hp.2
  change P.surgerySignedSeam hd j p ∈ (P.surgeryInteriorPatch D hb).target at hq
  have hpzero : p = (p.1, 0) := Prod.ext rfl hz
  rw [hpzero, P.surgerySignedSeam_zero] at hq
  have hi : (P.leftParam j p.1).val ∈ C.interior :=
    (P.surgeryInteriorPatch_preimage_target D hb).subset hq
  have hbound := hb (mem_iUnion.mpr ⟨j, Or.inl (P.leftParam j p.1).property⟩)
  exact C.model.disjoint_interior_boundary.le_bot ⟨hi, hbound⟩

theorem surgerySeamInteriorTransition_negative (P : TorusPairing C)
    (D : C.Components) (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (j : Fin P.count) {p : Torus × ℝ}
    (hp : p ∈ ((P.surgerySignedSeam hd j).trans (P.surgeryInteriorPatch D hb).symm).source)
    (hs : p.2 ≤ 0) :
    ((P.surgerySignedSeam hd j).trans (P.surgeryInteriorPatch D hb).symm) p =
      P.leftCollar j (p.1, halfSpaceOneLift (-p.2)) := by
  have hps := (P.surgerySignedSeam_source hd j).subset hp.1
  have hf := P.surgerySignedSeam_apply hd j p hps
  simp only [surgerySeamMap, hs, ↓reduceIte] at hf
  have hq : P.quotientMap (P.leftCollar j (p.1, halfSpaceOneLift (-p.2))) ∈
      (P.surgeryInteriorPatch D hb).target := by
    have hh := hp.2
    change P.surgerySignedSeam hd j p ∈ (P.surgeryInteriorPatch D hb).target at hh
    rwa [hf] at hh
  have hi : P.leftCollar j (p.1, halfSpaceOneLift (-p.2)) ∈ C.interior :=
    (P.surgeryInteriorPatch_preimage_target D hb).subset hq
  change (P.surgeryInteriorPatch D hb).symm (P.surgerySignedSeam hd j p) = _
  rw [hf]
  exact P.surgeryInteriorPatch_symm_quotientMap D hb hi

theorem surgerySeamInteriorTransition_positive (P : TorusPairing C)
    (D : C.Components) (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (j : Fin P.count) {p : Torus × ℝ}
    (hp : p ∈ ((P.surgerySignedSeam hd j).trans (P.surgeryInteriorPatch D hb).symm).source)
    (hs : 0 < p.2) :
    ((P.surgerySignedSeam hd j).trans (P.surgeryInteriorPatch D hb).symm) p =
      P.rightCollar j (P.matching j p.1, halfSpaceOneLift p.2) := by
  have hps := (P.surgerySignedSeam_source hd j).subset hp.1
  have hf := P.surgerySignedSeam_apply hd j p hps
  simp only [surgerySeamMap, not_le.mpr hs, ↓reduceIte] at hf
  have hq : P.quotientMap (P.rightCollar j (P.matching j p.1, halfSpaceOneLift p.2)) ∈
      (P.surgeryInteriorPatch D hb).target := by
    have hh := hp.2
    change P.surgerySignedSeam hd j p ∈ (P.surgeryInteriorPatch D hb).target at hh
    rwa [hf] at hh
  have hi : P.rightCollar j (P.matching j p.1, halfSpaceOneLift p.2) ∈ C.interior :=
    (P.surgeryInteriorPatch_preimage_target D hb).subset hq
  change (P.surgeryInteriorPatch D hb).symm (P.surgerySignedSeam hd j p) = _
  rw [hf]
  exact P.surgeryInteriorPatch_symm_quotientMap D hb hi

theorem contMDiffOn_surgerySeam_trans_interior_symm (P : TorusPairing C)
    (D : C.Components) (hb : (⋃ j, P.gluing.block j) ⊆ C.model.boundary C.Carrier)
    (hd : Pairwise fun i j => Disjoint (P.surgerySideCollar i).target
      (P.surgerySideCollar j).target)
    (j : Fin P.count) : ContMDiffOn signedCollarModel C.model ∞
      ((P.surgerySignedSeam hd j).trans (P.surgeryInteriorPatch D hb).symm)
      ((P.surgerySignedSeam hd j).trans (P.surgeryInteriorPatch D hb).symm).source := by
  intro p hp
  have hps := (P.surgerySignedSeam_source hd j).subset hp.1
  have hn := P.surgerySeamInteriorTransition_height_ne_zero D hb hd j hp
  by_cases hs : p.2 < 0
  · have hm : (p.1, halfSpaceOneLift (-p.2)) ∈ (P.leftCollar j).source := by
      rw [P.left_source]
      change max (-p.2) 0 < 1
      exact max_lt (by linarith [hps.1]) zero_lt_one
    have hlift : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ halfSpaceOneLift (-p.2) :=
      Manifold.contMDiffOn_halfSpaceOneLift.contMDiffAt (Ici_mem_nhds (neg_pos.mpr hs))
    have hneg : ContMDiffAt signedCollarModel 𝓘(ℝ) ∞
        (fun q : Torus × ℝ => -q.2) p := contMDiffAt_snd.neg
    have hl : ContMDiffAt signedCollarModel halfCollarModel ∞
        (fun q : Torus × ℝ => (q.1, halfSpaceOneLift (-q.2))) p :=
      contMDiffAt_fst.prodMk
        (hlift.comp (f := fun q : Torus × ℝ => -q.2) (g := halfSpaceOneLift) p hneg)
    have hf := ((P.leftCollar j).contMDiffOn.contMDiffAt
      ((P.leftCollar j).open_source.mem_nhds hm)).comp p hl
    apply (hf.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [((P.surgerySignedSeam hd j).trans
      (P.surgeryInteriorPatch D hb).symm).open_source.mem_nhds hp,
      (isOpen_lt continuous_snd continuous_const).mem_nhds hs] with q hq hqs
    exact P.surgerySeamInteriorTransition_negative D hb hd j hq hqs.le
  · have hspos : 0 < p.2 := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm hn)
    have hm : (P.matching j p.1, halfSpaceOneLift p.2) ∈ (P.rightCollar j).source := by
      rw [P.right_source]
      change max p.2 0 < 1
      exact max_lt hps.2 zero_lt_one
    have hlift : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ halfSpaceOneLift p.2 :=
      Manifold.contMDiffOn_halfSpaceOneLift.contMDiffAt (Ici_mem_nhds hspos)
    have hl : ContMDiffAt signedCollarModel halfCollarModel ∞
        (fun q : Torus × ℝ => (P.matching j q.1, halfSpaceOneLift q.2)) p :=
      ((P.matching j).contMDiff.contMDiffAt.comp p contMDiffAt_fst).prodMk
        (hlift.comp (f := fun q : Torus × ℝ => q.2) (g := halfSpaceOneLift) p
          contMDiffAt_snd)
    have hf := ((P.rightCollar j).contMDiffOn.contMDiffAt
      ((P.rightCollar j).open_source.mem_nhds hm)).comp p hl
    apply (hf.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [((P.surgerySignedSeam hd j).trans
      (P.surgeryInteriorPatch D hb).symm).open_source.mem_nhds hp,
      (isOpen_lt continuous_const continuous_snd).mem_nhds hspos] with q hq hqs
    exact P.surgerySeamInteriorTransition_positive D hb hd j hq hqs

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing
