module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HalfCollarApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionFibrationApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionTorusParam
public import DifferentialGeometry.Topology.Connected.FiniteCover

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Owner

variable {W : CompactCarrier.{u}}

theorem exists_superlevel_halfCollar_owner {U : Set W.Carrier} {f : W.Carrier → ℝ} {c : ℝ}
    {m : ℕ} (Q : Fin m → PieceEmbedding W)
    (hcov : ∀ x ∈ U, c ≤ f x → x ∈ ⋃ k, range (Q k).map)
    (hsub : ∀ k, ∀ x ∈ range (Q k).map, x ∈ U → c ≤ f x)
    (hdisj : Pairwise fun k k' => Disjoint (range (Q k).map ∩ U) (range (Q k').map ∩ U))
    (S : TorusSeam W) {δ : ℝ} (hδ : 0 < δ) (hSU : S.collar.target ⊆ U)
    (hval : ∀ p ∈ signedCollarSource, f (S.collar p) = c + δ * p.2) :
    ∃ k, range (Q k).map ∩ S.collar.target =
      S.collar '' {p | p ∈ signedCollarSource ∧ (if false then p.2 ≤ 0 else 0 ≤ p.2)} := by
  classical
  let N : Set (Torus × ℝ) := {p | p ∈ signedCollarSource ∧ (if false then p.2 ≤ 0 else 0 ≤ p.2)}
  have hNsrc : N ⊆ S.collar.source := fun p hp => S.source_eq ▸ hp.1
  have hNU : ∀ p ∈ N, S.collar p ∈ U := fun p hp => hSU (S.collar.map_source (hNsrc hp))
  have hNf : ∀ p ∈ N, c ≤ f (S.collar p) := by
    intro p hp
    rw [hval p hp.1]
    have h2 : 0 ≤ p.2 := hp.2
    nlinarith
  have hN : N = univ ×ˢ Ico (0 : ℝ) 1 := by
    ext p
    simp only [N, signedCollarSource, mem_ofPred_eq, Bool.false_eq_true, ite_false, mem_prod,
      mem_univ, mem_Ico, true_and]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, h2⟩, h1⟩
  have hNconn : IsPreconnected N := by
    rw [hN]
    exact isPreconnected_univ.prod isPreconnected_Ico
  let p₀ : N := ⟨((1, 1), 0), by
    rw [hN]
    exact ⟨mem_univ _, by norm_num⟩⟩
  let _ : Nonempty N := ⟨p₀⟩
  let _ : PreconnectedSpace N := Subtype.preconnectedSpace hNconn
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hcov _ (hNU p₀ p₀.2) (hNf p₀ p₀.2))
  let _ : Nonempty (Fin m) := ⟨k₀⟩
  let G : N → U := fun p => ⟨S.collar p, hNU p p.2⟩
  have hG : Continuous G := by
    apply Continuous.subtype_mk
    have hcont : ContinuousOn S.collar N :=
      S.collar.contMDiffOn_toFun.continuousOn.mono hNsrc
    exact continuousOn_iff_continuous_domRestrict.mp hcont
  let F : Fin m → Set U := fun k => Subtype.val ⁻¹' (range (Q k).map)
  have hFclosed : ∀ k, IsClosed (F k) := by
    intro k
    exact (Q k).isClosed_range.preimage continuous_subtype_val
  have hFdisj : Pairwise fun k k' => Disjoint (F k) (F k') := by
    intro k k' hkk'
    rw [Set.disjoint_left]
    intro x hx hx'
    exact (hdisj hkk').le_bot ⟨⟨hx, x.2⟩, ⟨hx', x.2⟩⟩
  let C : Set U := (⋃ k, F k)ᶜ
  have hcover : (⋃ k, F k) = Cᶜ := by ext x; simp [C]
  have hSC : G '' (univ : Set N) ⊆ Cᶜ := by
    rintro _ ⟨p, -, rfl⟩
    rw [← hcover]
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov _ (hNU p p.2) (hNf p p.2))
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨k, hk⟩ := IsPreconnected.subset_of_finite_disjoint_closed_cover hFclosed hFdisj
    hcover (isPreconnected_univ.image G hG.continuousOn) ⟨G p₀, ⟨p₀, mem_univ _, rfl⟩⟩ hSC
  refine ⟨k, ?_⟩
  have hsubk : S.collar '' N ⊆ range (Q k).map := by
    rintro _ ⟨p, hp, rfl⟩
    exact hk ⟨⟨p, hp⟩, mem_univ _, rfl⟩
  ext y
  constructor
  · rintro ⟨hyQ, hyT⟩
    have hsrc : S.collar.invFun y ∈ signedCollarSource :=
      S.source_eq ▸ S.collar.map_target' hyT
    refine ⟨S.collar.invFun y, ⟨hsrc, ?_⟩, S.collar.right_inv' hyT⟩
    have hf := hsub k y hyQ (hSU hyT)
    have hv := hval _ hsrc
    rw [show S.collar (S.collar.invFun y) = y from S.collar.right_inv' hyT] at hv
    change 0 ≤ (S.collar.invFun y).2
    by_contra hneg
    have hneg' := not_le.mp hneg
    nlinarith
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hsubk ⟨p, hp, rfl⟩, S.collar.map_source (hNsrc hp)⟩

theorem exists_positive_halfCollar_lift {U : Set W.Carrier} {f : W.Carrier → ℝ} {c : ℝ}
    {m : ℕ} (Q : Fin m → PieceEmbedding W)
    (hcov : ∀ x ∈ U, c ≤ f x → x ∈ ⋃ k, range (Q k).map)
    (hsub : ∀ k, ∀ x ∈ range (Q k).map, x ∈ U → c ≤ f x)
    (hdisj : Pairwise fun k k' => Disjoint (range (Q k).map ∩ U) (range (Q k').map ∩ U))
    (S : TorusSeam W) {δ : ℝ} (hδ : 0 < δ) (hSU : S.collar.target ⊆ U)
    (hval : ∀ p ∈ signedCollarSource, f (S.collar p) = c + δ * p.2) :
    ∃ (k : Fin m)
      (L : PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) (Q k).Piece ∞),
      L.source = halfCollarSource ∧ L.target = (Q k).map ⁻¹' S.collar.target ∧
      (∀ t, (𝓡∂ 3).IsBoundaryPoint (L (t, halfZero))) ∧
      ∀ t s (hs : 0 ≤ s), s < 1 → (Q k).map (L (t, halfSpacePoint s hs)) = S.collar (t, s) := by
  obtain ⟨k, hk⟩ := exists_superlevel_halfCollar_owner Q hcov hsub hdisj S hδ hSU hval
  obtain ⟨L, hsrc, htgt, hbd, heq⟩ := exists_halfCollar_of_torusSeam_of_range S (Q k) false hk
  exact ⟨k, L, hsrc, htgt, hbd, fun t s hs hs1 => heq t s hs hs1⟩

end Owner

namespace CircleRegion

variable {W : CompactCarrier.{u}} (R : CircleRegion W)

theorem exists_disjoint_nhds_levelTorus :
    ∃ N : ConnectedComponents R.BaseLevel → Set W.Carrier, (∀ c, IsOpen (N c)) ∧
      (∀ c, R.levelTorus c ⊆ N c) ∧ Pairwise fun c c' => Disjoint (N c) (N c') := by
  classical
  let K : ConnectedComponents R.BaseLevel → Set W.Carrier := fun c => R.levelTorus c
  have hK : ∀ c, IsCompact (K c) := fun c => R.isCompact_levelTorus c
  have hd : Pairwise fun c c' => Disjoint (K c) (K c') :=
    fun c c' h => R.pairwise_disjoint_levelTorus h
  obtain ⟨N, hNo, hKN, hNd⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_open_supersets_preserving_disjointness
      K hK (fun c c' => c ≠ c') (fun c c' h => hd h)
  exact ⟨N, hNo, hKN, hNd⟩

theorem exists_levelTorus_seams (V : Set W.Carrier) (hV : IsOpen V) (hZV : R.roundedLevel ⊆ V) :
    ∃ (δ : ConnectedComponents R.BaseLevel → ℝ) (S : ConnectedComponents R.BaseLevel → TorusSeam W),
      (∀ c, 0 < δ c) ∧ (∀ c, (S c).collar.target ⊆ V ∩ R.domain) ∧
      (∀ c, range (fun t => (S c).collar (t, 0)) = R.levelTorus c) ∧
      Pairwise (fun c c' => Disjoint (S c).collar.target (S c').collar.target) ∧
      ∀ c, ∀ p ∈ signedCollarSource, R.roundedFunction ((S c).collar p) = δ c * p.2 := by
  obtain ⟨N, hNo, hTN, hNd⟩ := R.exists_disjoint_nhds_levelTorus
  have h := fun c => R.exists_levelTorus_seam c (V ∩ N c) (hV.inter (hNo c))
    (subset_inter ((image_mono (preimage_mono (R.levelCircle_subset_level c))).trans hZV) (hTN c))
  choose δ hδ S hS hrange hval using h
  refine ⟨δ, S, hδ, fun c x hx => ⟨(hS c hx).1.1, (hS c hx).2⟩, hrange, fun c c' hcc' => ?_, hval⟩
  exact (hNd hcc').mono (fun x hx => (hS c hx).1.2) (fun x hx => (hS c' hx).1.2)

theorem exists_levelTorus_subset_range_roundedRegionPiece (c : ConnectedComponents R.BaseLevel) :
    ∃ j, R.levelTorus c ⊆ range (R.roundedRegionPiece j).map := by
  classical
  obtain ⟨x, hx⟩ := (R.isConnected_levelTorus c).nonempty
  have hxr : x ∈ ⋃ j, range (R.roundedRegionPiece j).map := by
    rw [R.iUnion_range_roundedRegionPiece]
    exact R.roundedLevel_subset_rounded (image_mono (preimage_mono (R.levelCircle_subset_level c)) hx)
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hxr
  let _ : Nonempty (ConnectedComponents R.roundedBase) := ⟨j₀⟩
  let F : ConnectedComponents R.roundedBase → Set W.Carrier :=
    fun j => range (R.roundedRegionPiece j).map
  let C : Set W.Carrier := (⋃ j, F j)ᶜ
  have hclosed : ∀ j, IsClosed (F j) := fun j => (R.roundedRegionPiece j).isClosed_range
  have hdisj : Pairwise fun j j' => Disjoint (F j) (F j') :=
    fun j j' h => R.pairwise_disjoint_range_roundedRegionPiece h
  have hcover : (⋃ j, F j) = Cᶜ := by ext x; simp [C]
  have hSC : R.levelTorus c ⊆ Cᶜ := by
    intro y hy
    rw [← hcover, R.iUnion_range_roundedRegionPiece]
    exact R.roundedLevel_subset_rounded (image_mono (preimage_mono (R.levelCircle_subset_level c)) hy)
  exact IsPreconnected.subset_of_finite_disjoint_closed_cover hclosed hdisj hcover
    (R.isConnected_levelTorus c).isPreconnected (R.isConnected_levelTorus c).nonempty hSC

theorem exists_negative_halfCollar (S : TorusSeam W) {δ : ℝ} (hδ : 0 < δ)
    (hSd : S.collar.target ⊆ R.domain)
    (hval : ∀ p ∈ signedCollarSource, R.roundedFunction (S.collar p) = δ * p.2)
    (j : ConnectedComponents R.roundedBase) (t₀ : Torus)
    (hj : S.collar (t₀, 0) ∈ range (R.roundedRegionPiece j).map) :
    ∃ L : PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1)
        (R.roundedRegionPiece j).Piece ∞,
      L.source = halfCollarSource ∧ L.target = (R.roundedRegionPiece j).map ⁻¹' S.collar.target ∧
      (∀ t, (𝓡∂ 3).IsBoundaryPoint (L (t, halfZero))) ∧
      ∀ t s (hs : 0 ≤ s), s < 1 →
        (R.roundedRegionPiece j).map (L (t, halfSpacePoint s hs)) = S.collar (t, -s) := by
  classical
  let e := Finite.equivFin (ConnectedComponents R.roundedBase)
  obtain ⟨k, rfl⟩ := e.symm.surjective j
  let P : Fin (Nat.card (ConnectedComponents R.roundedBase)) → PieceEmbedding W :=
    fun k => R.roundedRegionPiece (e.symm k)
  have hunion : (⋃ k, range (P k).map) = {x | x ∈ R.domain ∧ R.roundedFunction x ≤ 0} := by
    rw [← R.rounded_eq_sublevel, ← R.iUnion_range_roundedRegionPiece]
    exact e.symm.surjective.iUnion_comp fun j => range (R.roundedRegionPiece j).map
  have hdisj : Pairwise fun k k' => Disjoint (range (P k).map) (range (P k').map) :=
    fun k k' hkk' => R.pairwise_disjoint_range_roundedRegionPiece (e.symm.injective.ne hkk')
  have hval' : ∀ p ∈ signedCollarSource, R.roundedFunction (S.collar p) = 0 + δ * p.2 :=
    fun p hp => (hval p hp).trans (zero_add _).symm
  have hrange := halfCollar_range_eq_of_sublevelPieces P hunion hdisj S hδ hSd hval' k t₀ hj
  obtain ⟨L, hsrc, htgt, hbd, heq⟩ := exists_halfCollar_of_torusSeam_of_range S (P k) true hrange
  exact ⟨L, hsrc, htgt, hbd, fun t s hs hs1 => heq t s hs hs1⟩

theorem exists_boundaryTori_roundedRegionPiece (j : ConnectedComponents R.roundedBase) :
    ∃ (n : ℕ) (E : Geometrization.GraphPresentation.BoundaryTori (R.roundedRegionPiece j).toCarrier n),
      (R.roundedRegionPiece j).toCarrier.model.boundary (R.roundedRegionPiece j).toCarrier.Carrier =
        E.image := by
  classical
  obtain ⟨δ, S, hδ, hS, hrange, hdisjS, hval⟩ :=
    R.exists_levelTorus_seams univ isOpen_univ (subset_univ _)
  let P := R.roundedRegionPiece j
  let Own := {c : ConnectedComponents R.BaseLevel // R.levelTorus c ⊆ range P.map}
  have hzero : ∀ c t, (S c).collar (t, 0) ∈ R.levelTorus c := fun c t => by
    rw [← hrange c]
    exact mem_range_self t
  have hL : ∀ c : Own, ∃ L : PartialDiffeomorph halfCollarModel (𝓡∂ 3)
      (Torus × EuclideanHalfSpace 1) P.Piece ∞,
      L.source = halfCollarSource ∧ L.target = P.map ⁻¹' (S c.1).collar.target ∧
      (∀ t, (𝓡∂ 3).IsBoundaryPoint (L (t, halfZero))) ∧
      ∀ t s (hs : 0 ≤ s), s < 1 → P.map (L (t, halfSpacePoint s hs)) = (S c.1).collar (t, -s) :=
    fun c => R.exists_negative_halfCollar (S c.1) (hδ c.1) (fun x hx => (hS c.1 hx).2) (hval c.1) j
      (1, 1) (c.2 (hzero c.1 (1, 1)))
  choose L hLsrc hLtgt hLbd hLeq using hL
  let eo := Finite.equivFin Own
  have hbdry : ∀ (c : Own) (t : Torus), P.map (L c (t, halfZero)) = (S c.1).collar (t, 0) := by
    intro c t
    have h := hLeq c t 0 le_rfl one_pos
    rw [neg_zero] at h
    exact h
  refine ⟨Nat.card Own, ⟨fun i => L (eo.symm i), fun i => hLsrc (eo.symm i),
    fun i t => hLbd (eo.symm i) t, fun i i' hii' => ?_⟩, ?_⟩
  · change Disjoint (L (eo.symm i)).target (L (eo.symm i')).target
    rw [hLtgt, hLtgt]
    exact (hdisjS (fun h => hii' (eo.symm.injective (Subtype.ext h)))).preimage P.map
  · ext q
    constructor
    · intro hq
      have hq' : (𝓡∂ 3).IsBoundaryPoint (show P.Piece from q) := hq
      rw [roundedRegionPiece_isBoundaryPoint_iff] at hq'
      have hZ : P.map q ∈ R.roundedLevel := by
        rw [R.roundedLevel_eq]
        exact ⟨R.roundedRegionPiece_map_mem_domain j q, hq'⟩
      rw [← R.iUnion_levelTorus] at hZ
      obtain ⟨c, hc⟩ := mem_iUnion.mp hZ
      obtain ⟨j', hj'⟩ := R.exists_levelTorus_subset_range_roundedRegionPiece c
      have hjj : j' = j := by
        by_contra hne
        exact (R.pairwise_disjoint_range_roundedRegionPiece hne).le_bot
          ⟨hj' hc, mem_range_self q⟩
      subst hjj
      let c' : Own := ⟨c, hj'⟩
      rw [← hrange c] at hc
      obtain ⟨t, ht⟩ := hc
      refine mem_iUnion.mpr ⟨eo c', t, ?_⟩
      apply P.injective
      change P.map (L (eo.symm (eo c')) (t, halfZero)) = P.map q
      rw [eo.symm_apply_apply, hbdry c' t]
      exact ht
    · intro hq
      obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hq
      exact hLbd (eo.symm i) t

theorem rawPiece_of_roundedRegionPiece (j : ConnectedComponents R.roundedBase) :
    ∃ X : CompactCarrier.{u}, Nonempty (Geometrization.GraphPresentation.RawGraphPresentation X) ∧
      Nonempty (X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ (R.roundedRegionPiece j).Piece) := by
  obtain ⟨n, E, hb⟩ := R.exists_boundaryTori_roundedRegionPiece j
  exact R.rawPiece_of_roundedRegionPiece_of_boundaryTori j E hb

end CircleRegion

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
