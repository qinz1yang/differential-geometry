module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Piece
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HalfSpaceLiftPoint
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCollarStraightening
public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.OrientationDiffeomorphTransport
public import DifferentialGeometry.Topology.Compactness.Finite
public import DifferentialGeometry.Topology.Connected.ClosedCover
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open Set Function
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem isCompact_halfCollar_le :
    IsCompact {q : Torus × EuclideanHalfSpace 1 | q.2.1 0 ≤ 1 / 2} := by
  have hc : IsCompact ((univ : Set Torus) ×ˢ (halfSpaceOneLift '' Icc 0 (1 / 2))) :=
    isCompact_univ.prod (isCompact_Icc.image_of_continuousOn
      (contMDiffOn_halfSpaceOneLift.continuousOn.mono Icc_subset_Ici_self))
  refine hc.of_isClosed_subset (isClosed_le (((EuclideanSpace.proj 0).continuous.comp
    continuous_subtype_val).comp continuous_snd) continuous_const) fun q hq => ?_
  exact ⟨mem_univ _, q.2.1 0, ⟨q.2.2, hq⟩,
    (GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg _ q.2.2).trans
      (GraphManifold.halfPoint_eq_self q.2 q.2.2 rfl)⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori

theorem collar_cast {C : CompactCarrier.{u}} {n m : ℕ} (Γ : BoundaryTori C n) (hn : n = m)
    (i : Fin m) : (hn ▸ Γ : BoundaryTori C m).collar i = Γ.collar (Fin.cast hn.symm i) := by
  subst hn
  rfl

theorem image_cast {C : CompactCarrier.{u}} {n m : ℕ} (Γ : BoundaryTori C n) (hn : n = m) :
    (hn ▸ Γ : BoundaryTori C m).image = Γ.image := by
  subst hn
  rfl

theorem torusMap_mem_collar_target {C : CompactCarrier.{u}} {n : ℕ} (T : BoundaryTori C n)
    (a : Fin n) (t : Torus) : T.torusMap a t ∈ (T.collar a).target :=
  (T.collar a).map_source ((T.source_eq a).symm ▸ zero_mem_halfCollarSource t)

theorem exists_collar_mem_openPartition {C : CompactCarrier.{u}} {n : ℕ} (R : BoundaryTori C n)
    {m : ℕ} {O : Fin m → Set C.Carrier} (hOo : ∀ j, IsOpen (O j))
    (hOd : Pairwise (Disjoint on O)) (hOc : ∀ x, ∃ j, x ∈ O j) :
    ∃ o : Fin n → Fin m, ∀ i p, p ∈ halfCollarSource → R.collar i p ∈ O (o i) := by
  have h : ∀ i, ∃ j, ∀ p, p ∈ halfCollarSource → R.collar i p ∈ O j := by
    intro i
    let τ₀ : Torus := (1, 1)
    obtain ⟨j, hj⟩ := hOc (R.collar i (τ₀, halfZero))
    refine ⟨j, fun p hp => ?_⟩
    have hc : ContinuousOn (R.collar i) halfCollarSource := by
      rw [← R.source_eq i]
      exact (R.collar i).contMDiffOn.continuousOn
    have hcon := isPreconnected_halfCollarSource.image _ hc
    have hsub := hcon.subset_isClopen ⟨isClosed_of_openPartition hOo hOd hOc j, hOo j⟩
      ⟨_, ⟨(τ₀, halfZero), zero_mem_halfCollarSource τ₀, rfl⟩, hj⟩
    exact hsub ⟨p, hp, rfl⟩
  choose o ho using h
  exact ⟨o, ho⟩

theorem collar_target_subset_piece_of_mem {C : CompactCarrier.{u}} {m : ℕ}
    (T : BoundaryTori C m) (DQ : C.Components) (a : Fin m) {i : Fin DQ.count} {x : C.Carrier}
    (hx : x ∈ (T.collar a).target) (hxi : x ∈ (DQ.piece i : Set C.Carrier)) :
    (T.collar a).target ⊆ (DQ.piece i : Set C.Carrier) := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem_target_of_source_eq _ (T.source_eq a) hx
  exact target_subset_piece_of_source_eq DQ (T.collar a) (T.source_eq a)
    ((T.source_eq a).symm ▸ hp) hxi

theorem existsUnique_collar_target_subset_piece {C : CompactCarrier.{u}} {m : ℕ}
    (T : BoundaryTori C m) (DQ : C.Components) (a : Fin m) :
    ∃! i, (T.collar a).target ⊆ (DQ.piece i : Set C.Carrier) := by
  let t : Torus := (1, 1)
  have hmem : T.torusMap a t ∈ (T.collar a).target :=
    (T.collar a).map_source' (T.zero_mem_collarSource a t)
  obtain ⟨i, hi⟩ : ∃ i, T.torusMap a t ∈ (DQ.piece i : Set C.Carrier) :=
    mem_iUnion.mp (DQ.covers ▸ mem_univ _)
  refine ⟨i, collar_target_subset_piece_of_mem T DQ a hmem hi, fun j hj => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (DQ.disjoint hne) (hj hmem) hi

theorem pairwise_disjoint_range_torusMap {C : CompactCarrier.{u}} {n : ℕ} (B : BoundaryTori C n) :
    Pairwise fun i j => Disjoint (range (B.torusMap i)) (range (B.torusMap j)) := by
  intro i j h
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
  have h2 : B.torusMap j t' ∈ (B.collar j).target :=
    (B.collar j).map_source' (zero_mem_collarSource B j t')
  rw [ht'] at h2
  exact (B.disjoint h).le_bot ⟨(B.collar i).map_source' (zero_mem_collarSource B i t), h2⟩

private theorem range_subset_iUnion {C : CompactCarrier.{u}} {n m : ℕ} (B₀ : BoundaryTori C n)
    (B₁ : BoundaryTori C m) (h₁ : C.model.boundary C.Carrier = B₁.image) (i : Fin n) :
    range (B₀.torusMap i) ⊆ ⋃ r, range (B₁.torusMap r) := by
  rintro _ ⟨t, rfl⟩
  have hx : B₀.torusMap i t ∈ C.model.boundary C.Carrier := B₀.boundary_zero i t
  rw [h₁] at hx
  exact hx

theorem exists_equiv_torusMap_eq_comp_of_boundary_eq_image {C : CompactCarrier.{u}} {n m : ℕ}
    (B₀ : BoundaryTori C n) (B₁ : BoundaryTori C m) (h₀ : C.model.boundary C.Carrier = B₀.image)
    (h₁ : C.model.boundary C.Carrier = B₁.image) :
    ∃ σ : Fin n ≃ Fin m, ∃ ψ : Fin n → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus),
      ∀ i t, B₀.collar i (t, halfZero) = B₁.collar (σ i) (ψ i t, halfZero) := by
  classical
  have hc₀ (i : Fin n) : IsClosed (range (B₀.torusMap i)) :=
    (isCompact_range (B₀.torusMap_smooth i).continuous).isClosed
  have hc₁ (r : Fin m) : IsClosed (range (B₁.torusMap r)) :=
    (isCompact_range (B₁.torusMap_smooth r).continuous).isClosed
  have hpt (i : Fin n) : B₀.torusMap i 1 ∈ ⋃ r, range (B₁.torusMap r) :=
    range_subset_iUnion B₀ B₁ h₁ i ⟨1, rfl⟩
  choose r hr using fun i => Set.mem_iUnion.mp (hpt i)
  have hsub1 (i : Fin n) : range (B₀.torusMap i) ⊆ range (B₁.torusMap (r i)) :=
    subset_of_isPreconnected_of_subset_iUnion hc₁ (pairwise_disjoint_range_torusMap B₁)
      (isPreconnected_range (B₀.torusMap_smooth i).continuous) (range_subset_iUnion B₀ B₁ h₁ i)
      ⟨_, ⟨1, rfl⟩, hr i⟩
  have hsub2 (i : Fin n) : range (B₁.torusMap (r i)) ⊆ range (B₀.torusMap i) :=
    subset_of_isPreconnected_of_subset_iUnion hc₀ (pairwise_disjoint_range_torusMap B₀)
      (isPreconnected_range (B₁.torusMap_smooth (r i)).continuous)
      (range_subset_iUnion B₁ B₀ h₀ (r i)) ⟨_, hr i, ⟨1, rfl⟩⟩
  have hinj : Injective r := by
    intro i i' h
    by_contra hne
    have h1 : range (B₀.torusMap i) ⊆ range (B₀.torusMap i') := (hsub1 i).trans (h ▸ hsub2 i')
    exact (pairwise_disjoint_range_torusMap B₀ hne).le_bot ⟨⟨1, rfl⟩, h1 ⟨1, rfl⟩⟩
  have hsurj : Surjective r := by
    intro r'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (range_subset_iUnion B₁ B₀ h₀ r' ⟨1, rfl⟩)
    by_contra hne
    have hne' : r i ≠ r' := fun h => hne ⟨i, h⟩
    exact (pairwise_disjoint_range_torusMap B₁ hne').le_bot ⟨hsub1 i hi, ⟨1, rfl⟩⟩
  refine ⟨Equiv.ofBijective r ⟨hinj, hsurj⟩, ?_⟩
  have hψ : ∀ i : Fin n, ∃ φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus,
      ∀ t, B₀.collar i (t, halfZero) = B₁.collar (r i) (φ t, halfZero) := by
    intro i
    let c := B₁.collar (r i)
    let d := B₀.collar i
    have K1 (t : Torus) : ∃ t', d (t, halfZero) = c (t', halfZero) := by
      obtain ⟨t', ht'⟩ := hsub1 i ⟨t, rfl⟩
      exact ⟨t', ht'.symm⟩
    have K2 (t' : Torus) : ∃ t, c (t', halfZero) = d (t, halfZero) := by
      obtain ⟨t, ht⟩ := hsub2 i ⟨t', rfl⟩
      exact ⟨t, ht.symm⟩
    let f : Torus → Torus := fun t => (c.symm (d (t, halfZero))).1
    let g : Torus → Torus := fun t' => (d.symm (c (t', halfZero))).1
    have hf (t : Torus) : c.symm (d (t, halfZero)) = (f t, halfZero) := by
      obtain ⟨t', ht'⟩ := K1 t
      change c.symm (d (t, halfZero)) = ((c.symm (d (t, halfZero))).1, halfZero)
      rw [ht', c.symm_apply_apply (zero_mem_collarSource B₁ _ t')]
    have hg (t' : Torus) : d.symm (c (t', halfZero)) = (g t', halfZero) := by
      obtain ⟨t, ht⟩ := K2 t'
      change d.symm (c (t', halfZero)) = ((d.symm (c (t', halfZero))).1, halfZero)
      rw [ht, d.symm_apply_apply (zero_mem_collarSource B₀ _ t)]
    have hfe (t : Torus) : d (t, halfZero) = c (f t, halfZero) := by
      obtain ⟨t', ht'⟩ := K1 t
      rw [← hf t, ht', c.symm_apply_apply (zero_mem_collarSource B₁ _ t')]
    have hge (t' : Torus) : c (t', halfZero) = d (g t', halfZero) := by
      obtain ⟨t, ht⟩ := K2 t'
      rw [← hg t', ht, d.symm_apply_apply (zero_mem_collarSource B₀ _ t)]
    have hleft (t : Torus) : g (f t) = t := by
      have h1 : d.symm (c (f t, halfZero)) = (t, halfZero) := by
        rw [← hfe t, d.symm_apply_apply (zero_mem_collarSource B₀ _ t)]
      change (d.symm (c (f t, halfZero))).1 = t
      rw [h1]
    have hright (t' : Torus) : f (g t') = t' := by
      have h1 : c.symm (d (g t', halfZero)) = (t', halfZero) := by
        rw [← hge t', c.symm_apply_apply (zero_mem_collarSource B₁ _ t')]
      change (c.symm (d (g t', halfZero))).1 = t'
      rw [h1]
    have hfs : ContMDiff torusModel torusModel ∞ f :=
      contMDiff_fst.comp (c.symm.contMDiffOn.comp_contMDiff (B₀.torusMap_smooth i)
        fun t => (hfe t) ▸ c.map_source' (zero_mem_collarSource B₁ _ _))
    have hgs : ContMDiff torusModel torusModel ∞ g :=
      contMDiff_fst.comp (d.symm.contMDiffOn.comp_contMDiff (B₁.torusMap_smooth (r i))
        fun t' => (hge t') ▸ d.map_source' (zero_mem_collarSource B₀ _ _))
    refine ⟨
      { toFun := f
        invFun := g
        left_inv := hleft
        right_inv := hright
        contMDiff_toFun := hfs
        contMDiff_invFun := hgs }, hfe⟩
  choose ψ hψ using hψ
  exact ⟨ψ, fun i t => hψ i t⟩

private theorem isPreconnected_collar_target {C : CompactCarrier.{u}}
    (c : PartialDiffeomorph halfCollarModel C.model (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (hc : c.source = halfCollarSource) : IsPreconnected c.target := by
  rw [← c.toPartialEquiv.image_source_eq_target]
  refine IsPreconnected.image ?_ _ c.contMDiffOn.continuousOn
  rw [hc]
  exact isPreconnected_halfCollarSource

private theorem preservesOrientation_of_eqOn_inner {C : CompactCarrier.{u}}
    (c : PartialDiffeomorph halfCollarModel C.model (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (hc : c.source = halfCollarSource) (Φ : C.Carrier ≃ₘ⟮C.model, C.model⟯ C.Carrier)
    (hΦ : EqOn Φ id (c.target ∩ c.symm ⁻¹' {q | q.2.1 0 < 1 / 2})ᶜ) :
    Φ.preservesOrientation C.orientation C.orientation := by
  have hcoord : Continuous fun q : Torus × EuclideanHalfSpace 1 => q.2.1 0 :=
    ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).comp continuous_snd
  refine preservesOrientation_of_preconnected_cover Φ C.orientation fun y => ?_
  by_cases hy : y ∈ c.target
  · refine Or.inr ⟨c.target, c.open_target, isPreconnected_collar_target c hc, hy, ?_⟩
    let q : Torus × EuclideanHalfSpace 1 := ((1, 1), halfSpacePoint (3 / 4) (by norm_num))
    have hq : q ∈ c.source := by
      rw [hc]
      change (3 / 4 : ℝ) < 1
      norm_num
    let N := c.target ∩ c.symm ⁻¹' {q | 1 / 2 < q.2.1 0}
    have hN : IsOpen N := c.symm.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_target
      (isOpen_lt continuous_const hcoord)
    have hqN : c q ∈ N := by
      refine ⟨c.map_source' hq, ?_⟩
      change 1 / 2 < (c.symm (c q)).2.1 0
      rw [c.symm_apply_apply hq]
      change (1 / 2 : ℝ) < 3 / 4
      norm_num
    refine ⟨c q, c.map_source' hq, Filter.eventuallyEq_of_mem (hN.mem_nhds hqN) fun x hx => ?_⟩
    refine hΦ fun hxO => ?_
    have h1 : 1 / 2 < (c.symm x).2.1 0 := hx.2
    have h2 : (c.symm x).2.1 0 < 1 / 2 := hxO.2
    linarith
  · refine Or.inl ?_
    let K := c '' {q : Torus × EuclideanHalfSpace 1 | q.2.1 0 ≤ 1 / 2}
    have hKs : {q : Torus × EuclideanHalfSpace 1 | q.2.1 0 ≤ 1 / 2} ⊆ c.source := by
      intro q hq
      rw [hc]
      change q.2.1 0 < 1
      have : q.2.1 0 ≤ 1 / 2 := hq
      linarith
    have hK : IsCompact K := Seifert.isCompact_halfCollar_le.image_of_continuousOn
      (c.contMDiffOn.continuousOn.mono hKs)
    have hyK : y ∉ K := by
      rintro ⟨q, hq, rfl⟩
      exact hy (c.map_source' (hKs hq))
    refine Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hyK) fun x hx => ?_
    refine hΦ fun hxO => hx ⟨c.symm x, ?_, c.right_inv' hxO.1⟩
    have h2 : (c.symm x).2.1 0 < 1 / 2 := hxO.2
    exact h2.le

private theorem exists_single_straightening {W : CompactCarrier.{u}} {n : ℕ}
    (B₀ B₁ : BoundaryTori W n) (ψ : Fin n → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (h₀ : ∀ i t, B₀.collar i (t, halfZero) = B₁.collar i (ψ i t, halfZero)) (i : Fin n) :
    ∃ δ > (0 : ℝ), ∃ Φ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Φ.preservesOrientation W.orientation W.orientation ∧
      (∀ p : Torus × EuclideanHalfSpace 1, p.2.val 0 < δ →
        Φ (B₀.collar i p) = B₁.collar i (ψ i p.1, p.2)) ∧
      ∀ x, x ∉ (B₁.collar i).target → Φ x = x := by
  let c := B₁.collar i
  let c₁ := (Diffeomorph.prodCongr (ψ i)
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)).toPartialDiffeomorph.trans c
  have hcoord : Continuous fun q : Torus × EuclideanHalfSpace 1 => q.2.1 0 :=
    ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).comp continuous_snd
  let O := c.target ∩ c.symm ⁻¹' {q | q.2.1 0 < 1 / 2}
  have hO : IsOpen O := c.symm.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_target
    (isOpen_lt hcoord continuous_const)
  have hmem (t : Torus) : (t, halfZero) ∈ c.source := by
    rw [B₁.source_eq]
    exact zero_mem_halfCollarSource t
  have hK : range (fun p => B₀.collar i (p, halfZero)) ⊆ O := by
    rintro _ ⟨p, rfl⟩
    change B₀.collar i (p, halfZero) ∈ O
    rw [h₀]
    refine ⟨c.map_source' (hmem _), ?_⟩
    change (c.symm (c (ψ i p, halfZero))).2.1 0 < 1 / 2
    rw [c.symm_apply_apply (hmem _)]
    change (0 : ℝ) < 1 / 2
    norm_num
  have hsrc (p : Torus) : (p, halfZero) ∈ (B₀.collar i).source ∩ c₁.source := by
    refine ⟨?_, mem_univ _, hmem (ψ i p)⟩
    rw [B₀.source_eq]
    exact zero_mem_halfCollarSource p
  obtain ⟨δ, hδ, Φ, hΦ, hfix⟩ := exists_torusCollar_straightening (B₀.collar i) c₁ hsrc
    (fun p => h₀ i p) (fun p => B₀.boundary_zero i p) hO hK
  refine ⟨δ, hδ, Φ, preservesOrientation_of_eqOn_inner c (B₁.source_eq i) Φ hfix,
    fun p hp => hΦ p.1 p.2 hp, fun x hx => hfix fun hxO => hx hxO.1⟩

theorem exists_diffeomorph_straightening_collars {W : CompactCarrier.{u}} {n : ℕ}
    (B₀ B₁ : BoundaryTori W n) (ψ : Fin n → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (h₀ : ∀ i t, B₀.collar i (t, halfZero) = B₁.collar i (ψ i t, halfZero)) :
    ∃ δ > (0 : ℝ), ∃ Φ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Φ.preservesOrientation W.orientation W.orientation ∧
      (∀ i p, p ∈ halfCollarSource → p.2.val 0 < δ →
        Φ (B₀.collar i p) = B₁.collar i (ψ i p.1, p.2)) ∧
      ∀ x, (∀ i, x ∉ (B₁.collar i).target) → Φ x = x := by
  choose δ hδ Φ hΦo hΦa hΦs using exists_single_straightening B₀ B₁ ψ h₀
  have hB₁ (i : Fin n) (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
      B₁.collar i (ψ i p.1, p.2) ∈ (B₁.collar i).target := by
    refine (B₁.collar i).map_source' ?_
    rw [B₁.source_eq]
    exact hp
  have hB₀ (i : Fin n) (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource)
      (hlt : p.2.val 0 < δ i) : B₀.collar i p ∈ (B₁.collar i).target := by
    by_contra hx
    have h1 := hΦs i _ hx
    rw [hΦa i p hlt] at h1
    exact hx (h1 ▸ hB₁ i p hp)
  have key : ∀ k ≤ n, ∃ ε > (0 : ℝ), ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Ψ.preservesOrientation W.orientation W.orientation ∧
      (∀ i : Fin n, i.val < k → ∀ p, p ∈ halfCollarSource → p.2.val 0 < ε →
        Ψ (B₀.collar i p) = B₁.collar i (ψ i p.1, p.2)) ∧
      ∀ x, (∀ i : Fin n, i.val < k → x ∉ (B₁.collar i).target) → Ψ x = x := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨1, one_pos, Diffeomorph.refl _ _ _,
        Diffeomorph.preservesOrientation_refl _, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨ε, hε, Ψ, hΨo, hΨa, hΨs⟩ := ih (Nat.le_of_succ_le hk)
      let j : Fin n := ⟨k, hk⟩
      refine ⟨min ε (δ j), lt_min hε (hδ j), Ψ.trans (Φ j),
        Diffeomorph.preservesOrientation_trans hΨo (hΦo j), fun i hi p hp hlt => ?_,
        fun x hx => ?_⟩
      · change Φ j (Ψ (B₀.collar i p)) = _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
        · have hij : i ≠ j := fun e => by
            rw [e] at hik
            exact lt_irrefl _ hik
          rw [hΨa i hik p hp (lt_of_lt_of_le hlt (min_le_left _ _))]
          exact hΦs j _ fun hx => (B₁.disjoint hij).le_bot ⟨hB₁ i p hp, hx⟩
        · have hij : i = j := Fin.ext hik
          rw [hij]
          have hx := hB₀ j p hp (lt_of_lt_of_le hlt (min_le_right _ _))
          rw [hΨs _ fun i' hi' hx' => (B₁.disjoint (fun e => by
              rw [e] at hi'
              exact lt_irrefl k hi')).le_bot ⟨hx', hx⟩]
          exact hΦa j p (lt_of_lt_of_le hlt (min_le_right _ _))
      · change Φ j (Ψ x) = x
        rw [hΨs x fun i hi => hx i (Nat.lt_succ_of_lt hi)]
        exact hΦs j x (hx j (Nat.lt_succ_self k))
  obtain ⟨ε, hε, Ψ, hΨo, hΨa, hΨs⟩ := key n le_rfl
  exact ⟨ε, hε, Ψ, hΨo, fun i => hΨa i i.2, fun x hx => hΨs x fun i _ => hx i⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori
