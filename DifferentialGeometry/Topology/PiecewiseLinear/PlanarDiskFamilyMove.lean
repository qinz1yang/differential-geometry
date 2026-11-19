/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement
public import DifferentialGeometry.Topology.Connected.SeparatingComponent
public import DifferentialGeometry.Topology.PiecewiseLinear.AmbientPointMove
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem isPreconnected_compl_iUnion_of_isPreconnected_compl_aux {X ι : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Finite ι] {F : ι → Set X}
    (hF : ∀ i, IsClosed (F i)) (hd : Pairwise fun i j => Disjoint (F i) (F j))
    (hc : ∀ i, IsPreconnected (F i)ᶜ) : IsPreconnected (⋃ i, F i)ᶜ := by
  intro U V hU hV hsub ⟨a, haS, haU⟩ ⟨b, hbS, hbV⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hFcl : IsClosed (⋃ i, F i) := isClosed_iUnion_of_finite hF
  have hsep : Separates (⋃ i, F i) {a} {b} := by
    refine ⟨(⋃ i, F i)ᶜ ∩ U, (⋃ i, F i)ᶜ ∩ V, hFcl.isOpen_compl.inter hU,
      hFcl.isOpen_compl.inter hV, ?_, ?_, singleton_subset_iff.mpr ⟨haS, haU⟩,
      singleton_subset_iff.mpr ⟨hbS, hbV⟩⟩
    · rw [disjoint_iff_inter_eq_empty, ← hne]
      ext y
      constructor
      · rintro ⟨⟨hy, hyU⟩, -, hyV⟩
        exact ⟨hy, hyU, hyV⟩
      · rintro ⟨hy, hyU, hyV⟩
        exact ⟨⟨hy, hyU⟩, hy, hyV⟩
    · apply Subset.antisymm
      · rintro y (⟨hy, -⟩ | ⟨hy, -⟩) <;> exact hy
      · intro y hy
        rcases hsub hy with h1 | h1
        · exact Or.inl ⟨hy, h1⟩
        · exact Or.inr ⟨hy, h1⟩
  obtain ⟨i, U', V', hU', hV', hd', heq', ha', hb'⟩ :=
    exists_separates_of_finite_iUnion
      (fun O hO hconn => hO.isConnected_iff_isPathConnected.mp hconn)
      F hF hd isConnected_singleton isConnected_singleton hsep
  have haF : a ∈ (F i)ᶜ := fun h' => haS (mem_iUnion.mpr ⟨i, h'⟩)
  have hbF : b ∈ (F i)ᶜ := fun h' => hbS (mem_iUnion.mpr ⟨i, h'⟩)
  obtain ⟨y, -, hyU', hyV'⟩ := hc i U' V' hU' hV' heq'.symm.subset
    ⟨a, haF, ha' (mem_singleton a)⟩ ⟨b, hbF, hb' (mem_singleton b)⟩
  exact disjoint_left.mp hd' hyU' hyV'

theorem IsPLBall.isConnected_compl {D : Set Plane} (hD : IsPLBall 2 D) :
    IsConnected Dᶜ := by
  obtain ⟨J, rfl⟩ := exists_polygonalCircle_of_isPLBall_two hD
  have heq : J.closedRegionᶜ = J.exteriorRegion := by
    rw [J.closedRegion_eq_union]
    ext x
    constructor
    · intro hx
      have hxJ : x ∈ J.carrierᶜ := fun h => hx (Or.inr h)
      exact (J.interior_union_exterior.symm ▸ hxJ).resolve_left fun h => hx (Or.inl h)
    · intro hx hxunion
      rcases hxunion with hxI | hxJ
      · exact disjoint_left.mp J.disjoint_interior_exterior hxI hx
      · exact J.interior_union_exterior.subset (Or.inr hx) hxJ
  rw [heq]
  exact J.isConnected_exteriorRegion

theorem isPreconnected_sdiff_iUnion_of_disjoint_isPLBall_two
    {ι : Type*} [Finite ι] {U : Set Plane} {D : ι → Set Plane}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hD : ∀ i, IsPLBall 2 (D i)) (hDU : ∀ i, D i ⊆ U)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    IsPreconnected (U \ ⋃ i, D i) := by
  let C : Option ι → Set Plane := fun i => Option.elim i Uᶜ D
  have hC : ∀ i, IsClosed (C i) := by
    rintro (_ | i)
    · exact hU.isClosed_compl
    · exact (hD i).isPolyhedron.isClosed
  have hCd : Pairwise fun i j => Disjoint (C i) (C j) := by
    rintro (_ | i) (_ | j) hne
    · exact (hne rfl).elim
    · exact disjoint_left.mpr fun x hx hxD => hx (hDU j hxD)
    · exact disjoint_left.mpr fun x hxD hx => hx (hDU i hxD)
    · exact hdis (fun hij => hne (congrArg some hij))
  have hCc : ∀ i, IsPreconnected (C i)ᶜ := by
    rintro (_ | i)
    · change IsPreconnected (Uᶜ)ᶜ
      simpa only [compl_compl] using hconn
    · exact (hD i).isConnected_compl.isPreconnected
  have h := isPreconnected_compl_iUnion_of_isPreconnected_compl_aux hC hCd hCc
  have heq : (⋃ i, C i)ᶜ = U \ ⋃ i, D i := by
    rw [iUnion_option]
    change (Uᶜ ∪ ⋃ i, D i)ᶜ = U \ ⋃ i, D i
    simp only [compl_union, compl_compl, sdiff_eq]
  exact heq ▸ h

private theorem exists_isPLHomeomorphOn_map_disk_of_interior_inter
    {A B U : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsPLBall 2 A) (hB : IsPLBall 2 B)
    (hU : IsOpen U) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hinter : (interior A ∩ interior B).Nonempty) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn h univ univ ∧ EqOn h id Uᶜ ∧ h '' A = B := by
  classical
  obtain ⟨K, hKfin, hKspace⟩ := (hA.isPolyhedron.union hB.isPolyhedron).exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := ![A, B, A ∩ B]
  have hQ : ∀ i, IsPolyhedron (Q i) := by
    intro i
    fin_cases i
    · exact hA.isPolyhedron
    · exact hB.isPolyhedron
    · exact hA.isPolyhedron.inter hB.isPolyhedron
  have hQK : ∀ i, Q i ⊆ K.space := by
    rw [hKspace]
    intro i
    fin_cases i
    · exact subset_union_left
    · exact subset_union_right
    · exact inter_subset_left.trans subset_union_left
  obtain ⟨R, _, hRfin, hRcover⟩ := exists_isSubdivision_subcomplexes K Q hQ hQK
  let _ : Finite R.faces := hRfin.to_subtype
  let L (i : Fin 3) := restrict R (Q i)
  have hL (i : Fin 3) : (L i).space = Q i := restrict_space_of_eq_biUnion R (Q i) (hRcover i)
  let _ (i : Fin 3) : Finite (L i).faces := (restrict_faces_finite R (Q i)).to_subtype
  obtain ⟨x, hxA, hxB⟩ := hinter
  have hx : x ∈ closure (interior (Q 2)) := by
    apply subset_closure
    change x ∈ interior (A ∩ B)
    rw [interior_inter]
    exact ⟨hxA, hxB⟩
  obtain ⟨t, ht, htcard, _⟩ := exists_face_card_eq_finrank_succ_of_mem_closure (L 2)
    isOpen_interior (show interior (Q 2) ⊆ (L 2).space by rw [hL 2]; exact interior_subset) hx
  have htcard' : t.card = 3 := by simpa using htcard
  have htA : t ∈ (L 0).faces := ⟨ht.1, ht.2.trans inter_subset_left⟩
  have htB : t ∈ (L 1).faces := ⟨ht.1, ht.2.trans inter_subset_right⟩
  obtain ⟨f, hf, hfA, hffix⟩ := exists_isPLHomeomorphOn_straighten_to_face (L 0)
    ((hL 0).symm ▸ hA) htA htcard' hU ((hL 0).trans_le hAU)
  obtain ⟨g, hg, hgB, hgfix⟩ := exists_isPLHomeomorphOn_straighten_to_face (L 1)
    ((hL 1).symm ▸ hB) htB htcard' hU ((hL 1).trans_le hBU)
  rw [hL 0] at hfA
  rw [hL 1] at hgB
  change f '' A = convexHull ℝ (t : Set _) at hfA
  change g '' B = convexHull ℝ (t : Set _) at hgB
  refine ⟨f.trans g.symm, hf.trans hg.homeomorph_symm, ?_, ?_⟩
  · intro z hz
    change g.symm (f z) = z
    exact (congrArg g.symm (hffix hz)).trans (g.symm_apply_eq.mpr (hgfix hz).symm)
  · change (g.symm ∘ f) '' A = B
    rw [image_comp, hfA, ← hgB]
    exact g.symm_image_image B

private theorem exists_isPLHomeomorphOn_map_disk_eqOn_compl_aux
    {A B U : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsPLBall 2 A) (hB : IsPLBall 2 B)
    (hU : IsOpen U) (hc : IsPreconnected U) (hAU : A ⊆ U) (hBU : B ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn h univ univ ∧ EqOn h id Uᶜ ∧ h '' A = B := by
  obtain ⟨p, hp⟩ := hA.interior_nonempty
  obtain ⟨q, hq⟩ := hB.interior_nonempty
  obtain ⟨f, hf, hffix, hfp⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl hU hc
    (hAU (interior_subset hp)) (hBU (interior_subset hq))
  have hA' : IsPLBall 2 (f '' A) :=
    hA.of_isPLHomeomorphOn (hf.restrict hA.isPolyhedron (subset_univ A))
  have hfU : f '' U = U := by
    have hcompl : f '' Uᶜ = Uᶜ := hffix.image_eq.trans (image_id _)
    have h := f.image_compl Uᶜ
    simpa only [compl_compl, hcompl] using h
  have hAU' : f '' A ⊆ U := (image_mono hAU).trans hfU.subset
  have hqA : q ∈ interior (f '' A) := by
    rw [← f.image_interior]
    exact ⟨p, hp, hfp⟩
  obtain ⟨g, hg, hgfix, hgA⟩ := exists_isPLHomeomorphOn_map_disk_of_interior_inter hA' hB
    hU hAU' hBU ⟨q, hqA, hq⟩
  refine ⟨f.trans g, hf.trans hg, ?_, ?_⟩
  · intro z hz
    exact (congrArg g (hffix hz)).trans (hgfix hz)
  · exact (image_comp g f A).trans hgA

theorem exists_isPLHomeomorphOn_map_disk_family_eqOn_compl
    {ι : Type*} [Finite ι] {A B : ι → Set Plane} {U : Set Plane}
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hAU : ∀ i, A i ⊆ U) (hBU : ∀ i, B i ⊆ U)
    (hAdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ f : Plane ≃ₜ Plane, IsPLHomeomorphOn f univ univ ∧
      EqOn f id Uᶜ ∧ ∀ i, f '' A i = B i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hind : ∀ d : Finset ι, ∃ f : Plane ≃ₜ Plane,
      IsPLHomeomorphOn f univ univ ∧ EqOn f id Uᶜ ∧ ∀ i ∈ d, f '' A i = B i := by
    intro d
    induction d using Finset.induction_on with
    | empty =>
      have hid : IsPiecewiseAffineOn (id : Plane → Plane) univ :=
        isPiecewiseAffineOn_id isOpen_univ
      refine ⟨Homeomorph.refl Plane, ⟨bijOn_id univ, hid, ?_⟩,
        fun _ _ => rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩
      exact hid.congr fun _ hx => (bijOn_id univ).invOn_invFunOn.1 hx
    | @insert i d hi ih =>
      obtain ⟨f, hf, hfix, hmatch⟩ := ih
      let V : Set Plane := U \ ⋃ j : d, B j
      have hV : IsOpen V :=
        hU.sdiff (isClosed_iUnion_of_finite fun j : d => (hB j).isPolyhedron.isClosed)
      have hVconn : IsPreconnected V :=
        isPreconnected_sdiff_iUnion_of_disjoint_isPLBall_two hU hconn
          (fun j : d => hB j) (fun j : d => hBU j)
          (fun j k hjk => hBdis (fun hjk' => hjk (Subtype.ext hjk')))
      have hfU : f '' U = U := by
        have hcompl : f '' Uᶜ = Uᶜ := hfix.image_eq.trans (image_id _)
        have h := f.image_compl Uᶜ
        simpa only [compl_compl, hcompl] using h
      have hAi : IsPLBall 2 (f '' A i) :=
        (hA i).of_isPLHomeomorphOn (hf.restrict (hA i).isPolyhedron (subset_univ _))
      have hAiV : f '' A i ⊆ V := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨hfU.subset ⟨x, hAU i hx, rfl⟩, ?_⟩
        intro hmem
        obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
        obtain ⟨y, hy, heq⟩ := (hmatch j j.2).symm ▸ hj
        have hyx : y = x := f.injective heq
        exact disjoint_left.mp (hAdis (Ne.symm (ne_of_mem_of_not_mem j.2 hi))) hx (hyx ▸ hy)
      have hBiV : B i ⊆ V := by
        intro x hx
        refine ⟨hBU i hx, ?_⟩
        intro hmem
        obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
        exact disjoint_left.mp (hBdis (Ne.symm (ne_of_mem_of_not_mem j.2 hi))) hx hj
      obtain ⟨g, hg, hgfix, hgmatch⟩ :=
        exists_isPLHomeomorphOn_map_disk_eqOn_compl_aux hAi (hB i) hV hVconn hAiV hBiV
      refine ⟨f.trans g, hf.trans hg, ?_, ?_⟩
      · intro x hx
        change g (f x) = x
        rw [hfix hx]
        exact hgfix (fun hxV => hx hxV.1)
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          exact (image_comp g f (A i)).trans hgmatch
        · have hgB : EqOn g id (B j) := by
            intro x hx
            exact hgfix (fun hxV => hxV.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩))
          change (g ∘ f) '' A j = B j
          rw [image_comp, hmatch j hj]
          exact hgB.image_eq.trans (image_id _)
  obtain ⟨f, hf, hfix, hmatch⟩ := hind Finset.univ
  exact ⟨f, hf, hfix, fun i => hmatch i (Finset.mem_univ i)⟩

theorem exists_isPLHomeomorphOn_holed_disk_eqOn_outer_boundary
    {ι : Type*} [Finite ι] {D D' : Set Plane} {A B : ι → Set Plane} {φ : Plane → Plane}
    (hD : IsPLBall 2 D) (hD' : IsPLBall 2 D')
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hAD : ∀ i, A i ⊆ interior D) (hBD : ∀ i, B i ⊆ interior D')
    (hAdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hφ : IsPLHomeomorphOn φ (frontier D) (frontier D')) :
    ∃ f : Plane → Plane, IsPLHomeomorphOn f D D' ∧
      IsPLHomeomorphOn f (D \ ⋃ i, interior (A i)) (D' \ ⋃ i, interior (B i)) ∧
      EqOn f φ (frontier D) ∧
      ∀ i, f '' A i = B i ∧ f '' frontier (A i) = frontier (B i) := by
  obtain ⟨r, hr⟩ := id hD
  obtain ⟨r', hr'⟩ := id hD'
  have hφ' : IsPLHomeomorphOn φ (r '' stdSimplexBoundary 2) (r' '' stdSimplexBoundary 2) := by
    rwa [hr.image_stdSimplexBoundary, hr'.image_stdSimplexBoundary]
  obtain ⟨q, hq, hqφ⟩ := exists_isPLHomeomorphOn_of_stdSimplexBoundary hr hr' hφ'
  rw [hr.image_stdSimplexBoundary] at hqφ
  have hAq (i : ι) : IsPLBall 2 (q '' A i) :=
    (hA i).of_isPLHomeomorphOn
      (hq.restrict (hA i).isPolyhedron ((hAD i).trans interior_subset))
  have hAqD (i : ι) : q '' A i ⊆ interior D' :=
    (image_mono (hAD i)).trans (hq.image_interior rfl).subset
  have hAqdis : Pairwise fun i j => Disjoint (q '' A i) (q '' A j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hyx : y = x :=
      hq.bijOn.injOn (interior_subset (hAD j hy)) (interior_subset (hAD i hx)) heq
    exact disjoint_left.mp (hAdis hij) hx (hyx ▸ hy)
  obtain ⟨g, hg, hgfix, hgmatch⟩ := exists_isPLHomeomorphOn_map_disk_family_eqOn_compl
    hAq hB isOpen_interior hD'.isConnected_interior.isPreconnected hAqD hBD hAqdis hBdis
  have hgD : g '' D' = D' := by
    have hcompl : g '' (interior D')ᶜ = (interior D')ᶜ :=
      hgfix.image_eq.trans (image_id _)
    have hinterior : g '' interior D' = interior D' := by
      have h := g.image_compl (interior D')ᶜ
      simpa only [compl_compl, hcompl] using h
    rw [← hD'.closure_interior, g.image_closure, hinterior]
  have hgD' : IsPLHomeomorphOn g D' D' := by
    have h := hg.restrict hD'.isPolyhedron (subset_univ D')
    rwa [hgD] at h
  let f := g ∘ q
  have hf : IsPLHomeomorphOn f D D' := hq.trans hgD'
  have hmatch (i : ι) : f '' A i = B i := (image_comp g q (A i)).trans (hgmatch i)
  have hfi (i : ι) : IsPLHomeomorphOn f (A i) (B i) := by
    rw [← hmatch i]
    exact hf.restrict (hA i).isPolyhedron ((hAD i).trans interior_subset)
  have hinner : f '' (⋃ i, interior (A i)) = ⋃ i, interior (B i) := by
    rw [image_iUnion]
    congr 1
    funext i
    exact (hfi i).image_interior rfl
  have himage : f '' (D \ ⋃ i, interior (A i)) = D' \ ⋃ i, interior (B i) := by
    rw [hf.bijOn.injOn.image_sdiff_subset
      (iUnion_subset fun i => interior_subset.trans ((hAD i).trans interior_subset)),
      hf.image_eq, hinner]
  have hholes := hf.restrict
    (hD.isPolyhedron.sdiff_iUnion_interior_of_isPLBall_of_finrank (n := 1) (by simp) hA)
    sdiff_subset
  rw [himage] at hholes
  refine ⟨f, hf, hholes, ?_, fun i => ⟨hmatch i, ?_⟩⟩
  · intro x hx
    have hqx : q x ∈ frontier D' := by
      rw [hqφ hx]
      exact hφ.bijOn.mapsTo hx
    exact (hgfix hqx.2).trans (hqφ hx)
  · exact (hfi i).image_frontier rfl (hA i).isPolyhedron.isClosed (hB i).isPolyhedron.isClosed

end DifferentialGeometry.Topology.PiecewiseLinear
