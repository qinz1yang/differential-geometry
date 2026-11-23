/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CarrierSupportLocallyFinite
public import DifferentialGeometry.Topology.PiecewiseLinear.RelativeDerivedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexCollapse
public import DifferentialGeometry.Topology.PiecewiseLinear.SubdivisionCarriers
public import DifferentialGeometry.Topology.PiecewiseLinear.LinkSubdivision
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellComplexTopology

@[expose] public section

section GraphNeighborhoodSubdivision

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M}

theorem locallyFinite_simplexBody_subtype (𝒦 : LocallyFinitePLPieceIn Ea 3 M U) :
    LocallyFinite fun s : 𝒦.complex.faces =>
      (Subtype.val : U → M) ⁻¹' simplexBody 𝒦 s.1 := by
  intro x
  obtain ⟨V, hV, hfin⟩ := (locallyFinite_carrierSupport 𝒦).2 x.1 x.2
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro s ⟨y, hy, hyV⟩
  obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces s.2
  exact ⟨s.2, y.1, mem_iUnion₂.mpr ⟨v, hv, mem_iUnion₂.mpr ⟨s.1, ⟨s.2, hv⟩, hy⟩⟩,
    hyV⟩

theorem isClosed_graphSkeletonSpace_subtype [T2Space M]
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M U) :
    IsClosed ((Subtype.val : U → M) ⁻¹' graphSkeletonSpace 𝒦) := by
  let I := {s : 𝒦.complex.faces // s.1.card ≤ 2}
  have hclosed : ∀ s : I,
      IsClosed ((Subtype.val : U → M) ⁻¹' simplexBody 𝒦 s.1.1) := by
    intro s
    exact ((s.1.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (𝒦.continuousOn.mono (𝒦.complex.convexHull_subset_space s.1.2))).isClosed.preimage
        continuous_subtype_val
  have heq : (Subtype.val : U → M) ⁻¹' graphSkeletonSpace 𝒦 =
      ⋃ s : I, (Subtype.val : U → M) ⁻¹' simplexBody 𝒦 s.1.1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨⟨s, hs.1⟩, hs.2⟩, hx⟩
    · intro hx
      obtain ⟨s, hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨s.1.1, ⟨s.1.2, s.2⟩, hx⟩
  rw [heq]
  exact ((locallyFinite_simplexBody_subtype 𝒦).comp_injective
    (g := fun s : I => s.1) Subtype.val_injective).isClosed_iUnion hclosed

theorem isOpen_sdiff_graphSkeletonSpace [T2Space M]
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M U) :
    IsOpen (U \ graphSkeletonSpace 𝒦) := by
  exact hU.inter_preimage_val_iff.mp (isClosed_graphSkeletonSpace_subtype 𝒦).isOpen_compl

theorem exists_graph_subdivision_with_finite_carrier_assignment
    [FiniteDimensional ℝ Ea] [T2Space M] {ι : Type*} {W : Set M}
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M U)
    (h𝒦 : IsCombinatorialManifold 3 𝒦.complex) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W)
    (O : ι → Set M) (hO : ∀ i, IsOpen (O i)) (hcover : U ⊆ ⋃ i, O i) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M U)
      (car : VertexIndex 𝒦 𝒦' → Finset Ea),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ s ∈ 𝒦'.complex.faces, ∃ i, CarrierSupport 𝒦' s ⊆ O i) ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ simplexBody 𝒦 (car w)) ∧
      (∀ w, CarrierSupport 𝒦' w.1 ⊆ CarrierSupport 𝒦 (car w)) ∧
      (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
      ∀ w : VertexIndex 𝒦 𝒦', CarrierSupport 𝒦' w.1 ⊆ W := by
  classical
  let V : Bool → Set M := fun b => if b then W else U \ graphSkeletonSpace 𝒦
  have hV : ∀ b, IsOpen (V b) := by
    intro b
    cases b
    · exact isOpen_sdiff_graphSkeletonSpace hU 𝒦
    · exact hW
  have hcov : U ⊆ ⋃ p : Bool × ι, V p.1 ∩ O p.2 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    by_cases hxΓ : x ∈ graphSkeletonSpace 𝒦
    · exact mem_iUnion.mpr ⟨(true, i), hΓW hxΓ, hi⟩
    · exact mem_iUnion.mpr ⟨(false, i), ⟨hx, hxΓ⟩, hi⟩
  obtain ⟨𝒦', car, hsub, hmap, hman, hsmall, hcar, hbody, hsupport, hfinite⟩ :=
    exists_subdivision_with_finite_carrier_assignment hU 𝒦 h𝒦
      (fun p : Bool × ι => V p.1 ∩ O p.2) (fun p => (hV p.1).inter (hO p.2)) hcov
  refine ⟨𝒦', car, hsub, hmap, hman, ?_, hcar, hbody, hsupport, hfinite, ?_⟩
  · intro s hs
    obtain ⟨p, hp⟩ := hsmall s hs
    exact ⟨p.2, hp.trans inter_subset_right⟩
  · intro w
    obtain ⟨⟨b, i⟩, hi⟩ := hsmall w.1 w.2.1
    cases b
    · obtain ⟨v, hv⟩ := 𝒦'.complex.nonempty_of_mem_faces w.2.1
      have hbody : 𝒦'.map v ∈ simplexBody 𝒦' w.1 :=
        mem_image_of_mem _ (subset_convexHull ℝ _ hv)
      have hsup : 𝒦'.map v ∈ CarrierSupport 𝒦' w.1 :=
        mem_iUnion₂.mpr ⟨v, hv, mem_iUnion₂.mpr ⟨w.1, ⟨w.2.1, hv⟩, hbody⟩⟩
      exact False.elim ((hi hsup).1.2 (w.2.2.2 hbody))
    · exact hi.trans inter_subset_left

end DifferentialGeometry.Topology.PiecewiseLinear
end GraphNeighborhoodSubdivision

section ImageSubcomplex

open Set

namespace Geometry

namespace SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def imageSubcomplex (T : SimplicialComplex ℝ E) (A : SimplicialComplex ℝ F)
    (φ : E → F) : SimplicialComplex ℝ F where
  faces := {t | t ∈ A.faces ∧ ∃ s ∈ T.faces, (t : Set F) ⊆ φ '' (s : Set E)}
  isRelLowerSet_faces := by
    rintro t ⟨ht, s, hs, hts⟩
    refine ⟨A.nonempty_of_mem_faces ht, fun g hgt hg => ⟨A.down_closed ht hgt hg, s, hs, ?_⟩⟩
    exact (Finset.coe_subset.mpr hgt).trans hts
  indep h := A.indep h.1
  inter_subset_convexHull h₁ h₂ := A.inter_subset_convexHull h₁.1 h₂.1

theorem imageSubcomplex_faces_subset (T : SimplicialComplex ℝ E)
    (A : SimplicialComplex ℝ F) (φ : E → F) :
    (T.imageSubcomplex A φ).faces ⊆ A.faces := fun _ ht => ht.1

theorem imageSubcomplex_space [FiniteDimensional ℝ E]
    (T : SimplicialComplex ℝ E) (A : SimplicialComplex ℝ F) (φ : E → F)
    (hface : ∀ s ∈ T.faces, ∃ t ∈ A.faces, (t : Set F) = φ '' (s : Set E)) :
    (T.imageSubcomplex A φ).space =
      DifferentialGeometry.Topology.PiecewiseLinear.simplicialMap T φ '' T.space := by
  classical
  apply Subset.antisymm
  · intro y hy
    obtain ⟨t, ⟨-, s, hs, hts⟩, hyt⟩ := mem_space_iff.mp hy
    have hy' : y ∈ convexHull ℝ (φ '' (s : Set E)) := convexHull_mono hts hyt
    rw [← Finset.coe_image,
      ← DifferentialGeometry.Topology.PiecewiseLinear.image_convexHull_simplicialMap_of_finiteDimensional
        T φ hs] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, T.convexHull_subset_space hs hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, hts⟩ := hface s hs
    have hmem : DifferentialGeometry.Topology.PiecewiseLinear.simplicialMap T φ x ∈
        convexHull ℝ (t : Set F) := by
      rw [hts, ← Finset.coe_image,
        ← DifferentialGeometry.Topology.PiecewiseLinear.image_convexHull_simplicialMap_of_finiteDimensional
          T φ hs]
      exact mem_image_of_mem _ hxs
    exact (T.imageSubcomplex A φ).convexHull_subset_space ⟨ht, s, hs, hts.subset⟩ hmem

end SimplicialComplex

end Geometry
end ImageSubcomplex

section RelativeSimplexNeighborhood

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
private theorem centroid_pair_eq_combo (a b : E) (hab : a ≠ b) :
    ({a, b} : Finset E).centroid ℝ id = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
  rw [centroid_eq_sum _ (by simp), Finset.sum_insert (by simp [hab]), Finset.sum_singleton,
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  norm_num

open Classical in
private theorem centroid_triple_eq_combo (a b c : E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset E).centroid ℝ id =
      (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c := by
  rw [centroid_eq_sum _ (by simp), Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton,
    Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  norm_num [add_assoc]

open Classical in
theorem exists_mem_derivedNeighborhood_not_mem_relativeDerivedNeighborhood
    {K A : Geometry.SimplicialComplex ℝ E} (hA : A.faces ⊆ K.faces)
    {a b : E} (hab : a ≠ b) (habA : {a, b} ∈ A.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsA : s ∉ A.faces) (has : a ∈ s) (hbs : b ∈ s) :
    ∃ x, x ∈ (derivedNeighborhood K A).space ∧
      x ∉ (relativeDerivedNeighborhood hA A).space := by
  let g := s.centroid ℝ id
  let c := ({a, b} : Finset E).centroid ℝ id
  let r : Finset E := {a, b, g}
  let h := r.centroid ℝ id
  let x := ({c, g} : Finset E).centroid ℝ id
  let R := relativeBarycentricSubdivision hA
  have hgA : g ∉ A.space := notMem_space_of_notMem_faces hA hs hsA
    (centroid_mem_openSimplex_of_mem_faces K s hs)
  have haA : a ∈ A.space := A.subset_space habA
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or])
  have hbA : b ∈ A.space := A.subset_space habA
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true])
  have hag : a ≠ g := fun heq => hgA (heq ▸ haA)
  have hbg : b ≠ g := fun heq => hgA (heq ▸ hbA)
  have hcA : c ∈ A.space := A.convexHull_subset_space habA
    (({a, b} : Finset E).centroid_mem_convexHull (by simp))
  have hcg : c ≠ g := fun heq => hgA (heq ▸ hcA)
  have hflags : IsFlag K {s} := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simpa only [Finset.mem_singleton.mp ht] using hs
    · intro t ht u hu
      rw [Finset.mem_singleton.mp ht, Finset.mem_singleton.mp hu]
      exact Or.inl (Finset.Subset.refl _)
  have hr : r ∈ R.faces := by
    refine ⟨{a, b}, {s}, ?_, ?_⟩
    · refine ⟨Or.inr habA, hflags, ?_, ?_, Or.inl (by simp)⟩
      · intro t ht
        simpa only [Finset.mem_singleton.mp ht] using hsA
      · intro t ht v hv
        rw [Finset.mem_singleton.mp ht]
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact subset_convexHull ℝ _ has
        · exact subset_convexHull ℝ _ hbs
    · simp only [r, g, Finset.image_singleton, Finset.union_singleton, Finset.insert_comm]
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  have hgr : g ∈ r := by simp only [r, Finset.mem_insert, Finset.mem_singleton, or_true]
  have hgR : {g} ∈ R.faces :=
    R.down_closed hr (Finset.singleton_subset_iff.mpr hgr) (Finset.singleton_nonempty g)
  have hrA : r ∉ A.faces := fun hrA => hgA (A.subset_space hrA hgr)
  have hgAf : {g} ∉ A.faces := fun hgAf =>
    hgA (A.subset_space hgAf (by simp only [Finset.mem_coe, Finset.mem_singleton]))
  have hflagR : IsFlag R {{g}, r} := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hgR
      · exact hr
    · intro t ht u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
      · exact Or.inl (Finset.Subset.refl _)
      · exact Or.inl (Finset.singleton_subset_iff.mpr hgr)
      · exact Or.inr (Finset.singleton_subset_iff.mpr hgr)
      · exact Or.inl (Finset.Subset.refl _)
  have hhgface : {h, g} ∈ (relativeSecondDerived hA).faces := by
    refine ⟨∅, {{g}, r}, ?_, ?_⟩
    · refine ⟨Or.inl rfl, hflagR, ?_, ?_, Or.inr (by simp)⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hgAf
        · exact hrA
      · intro t ht
        simp only [Finset.coe_empty, empty_subset]
    · simp only [Finset.image_insert, Finset.image_singleton, Finset.centroid_singleton,
        id_eq, Finset.empty_union, h, Finset.pair_comm]
  have hhg : h ≠ g := by
    intro heq
    have heqr : r = {g} := injOn_faces_of_mem_openSimplex R
      (centroid_mem_openSimplex_of_mem_faces R) hr hgR
      (by simpa only [Finset.centroid_singleton, id_eq, h] using heq)
    have hcard : r.card = 3 := by
      norm_num [r, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hab, hag, hbg]
    rw [heqr] at hcard
    norm_num at hcard
  have hcombo : (3 / 4 : ℝ) • h + (1 / 4 : ℝ) • g = x := by
    dsimp [h, r, x]
    rw [centroid_triple_eq_combo a b g hab hag hbg,
      centroid_pair_eq_combo c g hcg]
    dsimp [c]
    rw [centroid_pair_eq_combo a b hab]
    simp only [smul_add, smul_smul]
    module
  have hxopen : x ∈ Analysis.Convex.openSimplex ({h, g} : Finset E) := by
    refine ⟨fun v => if v = h then (3 / 4 : ℝ) else 1 / 4, ?_, ?_, ?_⟩
    · intro v hv
      dsimp only
      split <;> norm_num
    · norm_num [hhg, hhg.symm]
    · simpa [hhg, hhg.symm] using hcombo
  have he : {c, g} ∈ (barycentricSubdivision K).faces := by
    refine ⟨{{a, b}, s}, ?_, by simp, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hA habA
        · exact hs
      · have hsub : {a, b} ⊆ s :=
          Finset.insert_subset_iff.mpr ⟨has, Finset.singleton_subset_iff.mpr hbs⟩
        intro t ht u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu
        rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
        · exact Or.inl (Finset.Subset.refl _)
        · exact Or.inl hsub
        · exact Or.inr hsub
        · exact Or.inl (Finset.Subset.refl _)
    · simp [c, g]
  have hxN : x ∈ (derivedNeighborhood K A).space := by
    have hxface : {x} ∈ (derivedNeighborhood K A).faces :=
      (singleton_centroid_mem_derivedNeighborhood_iff K A he).mpr
        ⟨{a, b}, habA, by simp [c]⟩
    exact (derivedNeighborhood K A).subset_space hxface (by simp)
  have hgK : {g} ∈ (barycentricSubdivision K).faces := by
    refine ⟨{s}, hflags, by simp, ?_⟩
    simp [g]
  have hgNface : {g} ∉ (derivedNeighborhood K A).faces := by
    intro hmem
    have hm : {({g} : Finset E).centroid ℝ id} ∈ (derivedNeighborhood K A).faces := by
      simpa only [Finset.centroid_singleton, id_eq] using hmem
    obtain ⟨t, ht, htg⟩ := (singleton_centroid_mem_derivedNeighborhood_iff K A hgK).mp hm
    have htgs : t.centroid ℝ id = s.centroid ℝ id := Finset.mem_singleton.mp htg
    exact hsA ((injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) (hA ht) hs htgs) ▸ ht)
  have hgK₂ : {g} ∈ (secondDerived K).faces :=
    (barycentricSubdivision_isSubdivision (barycentricSubdivision K)).singleton_mem hgK
  have hgN : g ∉ (derivedNeighborhood K A).space :=
    notMem_space_of_notMem_faces (derivedNeighborhood_faces_subset K A) hgK₂ hgNface
      (mem_openSimplex_singleton g)
  refine ⟨x, hxN, ?_⟩
  intro hxR
  obtain ⟨t, ht, hxt⟩ := (relativeDerivedNeighborhood hA A).mem_space_iff.mp hxR
  have hsub : {h, g} ⊆ t := face_subset_of_mem_openSimplex_of_mem_convexHull
    (relativeSecondDerived hA) hhgface ht.1 hxopen hxt
  exact hgN (ht.2 (subset_convexHull ℝ _ (hsub (by simp))))

open Classical in
theorem mem_faces_of_relativeDerivedNeighborhood_space_eq
    {K A : Geometry.SimplicialComplex ℝ E} (hA : A.faces ⊆ K.faces)
    (hspace : (relativeDerivedNeighborhood hA A).space = (derivedNeighborhood K A).space)
    {a b : E} (hab : a ≠ b) (habA : {a, b} ∈ A.faces)
    {s : Finset E} (hs : s ∈ K.faces) (has : a ∈ s) (hbs : b ∈ s) : s ∈ A.faces := by
  by_contra hsA
  obtain ⟨x, hx, hxnot⟩ :=
    exists_mem_derivedNeighborhood_not_mem_relativeDerivedNeighborhood hA hab habA hs hsA has hbs
  exact hxnot (hspace.symm ▸ hx)
end DifferentialGeometry.Topology.PiecewiseLinear
end RelativeSimplexNeighborhood

section SubdivisionEdgeEnds

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem eq_of_neighbors_on_segment (K : Geometry.SimplicialComplex ℝ E) {a b c d : E}
    (hca : c ≠ a) (hda : d ≠ a) (hac : ({a, c} : Finset E) ∈ K.faces)
    (had : ({a, d} : Finset E) ∈ K.faces) (hc : c ∈ segment ℝ a b)
    (hd : d ∈ segment ℝ a b) : c = d := by
  classical
  have hlink : ∀ z : E, z ≠ a → ({a, z} : Finset E) ∈ K.faces →
      z ∈ (SimplicialComplex.geometricLink K {a}).space := by
    intro z hza haz
    have hz : ({z} : Finset E) ∈ (SimplicialComplex.geometricLink K {a}).faces := by
      apply (SimplicialComplex.mem_geometricLink_singleton K a {z}).mpr
      exact ⟨by simp, by simpa using hza.symm, by simpa using haz⟩
    exact (SimplicialComplex.geometricLink K {a}).convexHull_subset_space hz
      (subset_convexHull ℝ _ (by simp))
  rw [segment_eq_image'] at hc hd
  obtain ⟨α, hα, hc⟩ := hc
  obtain ⟨β, hβ, hd⟩ := hd
  beta_reduce at hc hd
  have hαpos : 0 < α := by
    rcases hα.1.eq_or_lt with h0 | h0
    · exact (hca (by rw [← hc, ← h0, zero_smul, add_zero])).elim
    · exact h0
  have hβpos : 0 < β := by
    rcases hβ.1.eq_or_lt with h0 | h0
    · exact (hda (by rw [← hd, ← h0, zero_smul, add_zero])).elim
    · exact h0
  apply (isRadiallyInjective_geometricLink K).eq_of_add_smul_eq
    (hlink c hca hac) (hlink d hda had) hβpos hαpos
  rw [← hc, ← hd, add_sub_cancel_left, add_sub_cancel_left, smul_smul, smul_smul, mul_comm]

theorem IsSubdivision.exists_unique_neighbor_in_segment
    {K K' : Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (hsub : IsSubdivision K' K)
    {a b : E} (hab : a ≠ b) (he : ({a, b} : Finset E) ∈ K.faces)
    (ha : ({a} : Finset E) ∈ K'.faces) :
    ∃ c, c ≠ a ∧ ({a, c} : Finset E) ∈ K'.faces ∧ c ∈ segment ℝ a b ∧
      ∀ d, d ≠ a → ({a, d} : Finset E) ∈ K'.faces → d ∈ segment ℝ a b → d = c := by
  classical
  have _ : ({a} : Finset E) ∈ K'.faces := ha
  obtain ⟨n, c, hn, hc0, hcn, hmono, -, hedge, -, -⟩ :=
    hsub.exists_path_of_edge (Set.toFinite K'.faces) hab he
  have h1n : 1 ≤ n := hn
  have hc1pos : 0 < c 1 := by
    have h := hmono (show (0 : ℕ) ∈ Iic n by simp)
      (show (1 : ℕ) ∈ Iic n by simpa using h1n) (by norm_num)
    simpa [hc0] using h
  have hc1le : c 1 ≤ 1 := by
    rcases lt_or_eq_of_le h1n with hlt | heq
    · calc c 1 ≤ c n := (hmono (show (1 : ℕ) ∈ Iic n by simpa using hlt.le)
          (show n ∈ Iic n by simp) hlt).le
        _ = 1 := hcn
    · simpa [heq] using hcn.le
  have hc1Icc : c 1 ∈ Icc (0 : ℝ) 1 := ⟨hc1pos.le, hc1le⟩
  have hseg : AffineMap.lineMap a b (c 1) ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap ℝ a b]
    exact ⟨c 1, hc1Icc, rfl⟩
  have hac : ({a, AffineMap.lineMap a b (c 1)} : Finset E) ∈ K'.faces := by
    simpa [hc0, AffineMap.lineMap_apply_zero] using hedge 0 hn
  have hca : AffineMap.lineMap a b (c 1) ≠ a := by
    intro h
    have hc10 : c 1 = 0 :=
      (AffineMap.lineMap_injective ℝ hab) (by simpa [AffineMap.lineMap_apply_zero] using h)
    linarith
  refine ⟨AffineMap.lineMap a b (c 1), hca, hac, hseg, ?_⟩
  intro d hda had hd
  exact (eq_of_neighbors_on_segment K' hca hda hac had hseg hd).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end SubdivisionEdgeEnds
