import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubdivision
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin

open Set Filter Topology
open scoped Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
private theorem eq_of_isPLBall_of_boundary_subset
    {m : ℕ}
    (ih : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces],
      IsCombinatorialManifoldWithBoundary m K →
      IsCombinatorialManifoldWithBoundary m A → A.space ⊆ K.space →
      A.space ∩ closure (K.space \ A.space) =
        closure ((boundaryComplex m A).space \ (boundaryComplex m K).space))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (LA LK : Geometry.SimplicialComplex ℝ E) [Finite LA.faces] [Finite LK.faces]
    (hLAball : IsPLBall m LA.space) (hLKball : IsPLBall m LK.space)
    (hLAK : LA.space ⊆ LK.space)
    (hbound : (boundaryComplex m LA).space ⊆ (boundaryComplex m LK).space) :
    LA.space = LK.space := by
  classical
  cases m with
  | zero =>
      obtain ⟨p, hp⟩ := isPLBall_zero_iff.mp hLAball
      obtain ⟨q, hq⟩ := isPLBall_zero_iff.mp hLKball
      rw [hp, hq] at hLAK ⊢
      have hpq : p = q := by simpa using hLAK (mem_singleton p)
      rw [hpq]
  | succ k =>
      have hLAman := hLAball.isCombinatorialManifoldWithBoundary
      have hLKman := hLKball.isCombinatorialManifoldWithBoundary
      have hM := ih (E := E) (K := LK) (A := LA) hLKman hLAman hLAK
      have hdiff : (boundaryComplex (k + 1) LA).space \
          (boundaryComplex (k + 1) LK).space = ∅ :=
        Set.sdiff_eq_empty.mpr hbound
      rw [hdiff, closure_empty] at hM
      by_contra hne
      have hU : ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space).Nonempty := by
        obtain ⟨x, hxK, hxA⟩ : ∃ x, x ∈ LK.space ∧ x ∉ LA.space := by
          by_contra h
          apply hne
          apply Subset.antisymm hLAK
          intro x hxK
          by_contra hxA
          exact h ⟨x, hxK, hxA⟩
        exact ⟨⟨x, hxK⟩, ⟨hxK, hxA⟩⟩
      have hU' : ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) ≠ univ := by
        intro huniv
        obtain ⟨x, hx⟩ := hLAball.nonempty
        have hxU : (⟨x, hLAK hx⟩ : LK.space) ∈
            ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) := by
          rw [huniv]
          exact mem_univ _
        exact hxU.2 hx
      have hconn : ConnectedSpace LK.space := Subtype.connectedSpace hLKball.isConnected
      obtain ⟨y, hy⟩ := (@nonempty_frontier_iff LK.space inferInstance
        hconn.toPreconnectedSpace ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space)).mpr
        ⟨hU, hU'⟩
      have hycl : (y : E) ∈ closure (LK.space \ LA.space) := by
        have himg : ((↑) : LK.space → E) '' ((↑) ⁻¹' (LK.space \ LA.space)) =
            LK.space \ LA.space := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact hw
          · intro hz
            exact ⟨⟨z, hz.1⟩, hz, rfl⟩
        rw [← himg]
        exact closure_subtype.mp hy.1
      have hcompl : ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space)ᶜ =
          (↑) ⁻¹' LA.space := by
        ext z
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
        constructor
        · intro hz
          by_contra h
          exact hz ⟨z.2, h⟩
        · intro hz h
          exact h.2 hz
      have hUeq : ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) =
          ((↑) ⁻¹' LA.space)ᶜ := by
        rw [← hcompl, compl_compl]
      have hUopen : IsOpen ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) := by
        rw [hUeq]
        exact (hLAball.isPolyhedron.isClosed.preimage continuous_subtype_val).isOpen_compl
      have hyU : y ∉ ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) := by
        have h : y ∉ interior ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) := hy.2
        rwa [hUopen.interior_eq] at h
      have hyLA : (y : E) ∈ LA.space := by
        have hyc : y ∈ ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space)ᶜ := hyU
        rwa [hcompl] at hyc
      have : (y : E) ∈ LA.space ∩ closure (LK.space \ LA.space) := ⟨hyLA, hycl⟩
      rw [hM] at this
      exact this


open Classical in
private theorem vertex_inter_residual_mem_closure_boundary_sdiff
    {m : ℕ}
    (ih : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces],
      IsCombinatorialManifoldWithBoundary m K →
      IsCombinatorialManifoldWithBoundary m A → A.space ⊆ K.space →
      A.space ∩ closure (K.space \ A.space) =
        closure ((boundaryComplex m A).space \ (boundaryComplex m K).space))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (m + 1) A) (hAK : A.faces ⊆ K.faces)
    {x : E} (hxA : {x} ∈ A.faces)
    (hxR : {x} ∈ (subcomplexGeneratedBy K A.facesᶜ).faces) :
    x ∈ closure ((boundaryComplex (m + 1) A).space \ (boundaryComplex (m + 1) K).space) := by
  classical
  let B := boundaryComplex (m + 1) A
  let D := boundaryComplex (m + 1) K
  let I := restrict B D.space
  let LA := SimplicialComplex.geometricLink A {x}
  let LK := SimplicialComplex.geometricLink K {x}
  let _ : Finite B.faces := (boundaryComplex_faces_finite (m + 1) A).to_subtype
  let _ : Finite D.faces := (boundaryComplex_faces_finite (m + 1) K).to_subtype
  let _ : Finite LA.faces :=
    ((Set.toFinite A.faces).subset (geometricLink_faces_subset A {x})).to_subtype
  let _ : Finite LK.faces :=
    ((Set.toFinite K.faces).subset (geometricLink_faces_subset K {x})).to_subtype
  have hBA : B.faces ⊆ A.faces := boundaryComplex_faces_subset (m + 1) A
  have hBK : B.faces ⊆ K.faces := hBA.trans hAK
  have hDK : D.faces ⊆ K.faces := boundaryComplex_faces_subset (m + 1) K
  have hLAK : LA.space ⊆ LK.space := space_mono_of_faces_subset
    (fun _ ht => ⟨ht.1, ht.2.1, hAK ht.2.2⟩)
  have hnot := not_geometricLink_space_subset_of_mem_subcomplexGeneratedBy_compl K A hAK
    hxA hxR
  have hxspace : x ∈ A.space := A.subset_space hxA (Finset.mem_singleton_self x)
  have hxres : x ∈ closure (K.space \ A.space) := by
    rw [closure_space_sdiff_space_eq_subcomplexGeneratedBy K K A Subset.rfl hAK]
    exact (subcomplexGeneratedBy K A.facesᶜ).subset_space hxR (Finset.mem_singleton_self x)
  have hxB : x ∈ B.space := inter_closure_sdiff_space_subset_boundaryComplex K A hK hA hAK
    ⟨hxspace, hxres⟩
  by_contra hxcl
  have hDnear : D.space ∈ 𝓝[B.space] x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxcl)]
      with y hyB hycl
    by_contra hyD
    exact hycl (subset_closure ⟨hyB, hyD⟩)
  have hxD : x ∈ D.space := mem_of_mem_nhdsWithin hxB hDnear
  have hIspace : I.space = B.space ∩ D.space :=
    restrict_space_eq_inter_of_faces_subset K B D hBK hDK
  have hInear : I.space ∈ 𝓝[B.space] x := by
    rw [hIspace]
    exact Filter.inter_mem self_mem_nhdsWithin hDnear
  have hlink := geometricLink_eq_of_space_mem_nhdsWithin (restrict_faces_subset B D.space)
    hInear
  have hID : I.faces ⊆ D.faces := fun _ hs =>
    ((mem_restrict_faces_iff_of_faces_subset K B D hBK hDK).mp hs).2
  have hbound : (boundaryComplex m LA).space ⊆ (boundaryComplex m LK).space := by
    rw [← geometricLink_boundaryComplex, ← geometricLink_boundaryComplex, ← hlink]
    exact space_mono_of_faces_subset fun _ hs => ⟨hs.1, hs.2.1, hID hs.2.2⟩
  have hAball : IsPLBall m LA.space :=
    (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision A A hA
      (IsSubdivision.refl _) hxA).mpr hxB
  have hKball : IsPLBall m LK.space :=
    (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision K K hK
      (IsSubdivision.refl _) (hAK hxA)).mpr hxD
  have heq := eq_of_isPLBall_of_boundary_subset (ih := ih) LA LK hAball hKball hLAK hbound
  exact hnot heq.symm.subset



open Classical in
private theorem inter_closure_aux_zero
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 0 K)
    (hA : IsCombinatorialManifoldWithBoundary 0 A) (_hAK : A.space ⊆ K.space) :
    A.space ∩ closure (K.space \ A.space) =
      closure ((boundaryComplex 0 A).space \ (boundaryComplex 0 K).space) := by
  classical
  have hzero : ∀ L : Geometry.SimplicialComplex ℝ E, [Finite L.faces] →
      IsCombinatorialManifoldWithBoundary 0 L → (boundaryComplex 0 L).space = ∅ := by
    intro L _ hL
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨s, ⟨-, t, ht, -, hcard, -⟩, -⟩ := (boundaryComplex 0 L).mem_space_iff.mp hx
    have := Finset.card_pos.mpr (L.nonempty_of_mem_faces ht)
    omega
  have hzeroK := hzero K hK
  have hzeroA := hzero A hA
  rw [hzeroK, hzeroA, sdiff_empty, closure_empty]
  have hfaces_fin : K.faces.Finite := Set.toFinite _
  have hconv : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E)).Finite := by
    intro s hs
    have hcard : s.card ≤ 1 := hK.card_le_one hs
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp h0
      rw [hs0]
      simp
    · have h1 : s.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      simp
  have hfin : K.space.Finite := by
    rw [show K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set E) by
      ext x
      simp only [mem_iUnion, exists_prop, Geometry.SimplicialComplex.mem_space_iff]]
    exact hfaces_fin.biUnion hconv
  have hcl : closure (K.space \ A.space) = K.space \ A.space :=
    (hfin.subset sdiff_subset).isClosed.closure_eq
  rw [hcl]
  exact eq_empty_iff_forall_notMem.mpr fun x hx => hx.2.2 hx.1



open Classical in
private theorem inter_closure_aux :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces],
      IsCombinatorialManifoldWithBoundary n K →
      IsCombinatorialManifoldWithBoundary n A → A.space ⊆ K.space →
      A.space ∩ closure (K.space \ A.space) =
        closure ((boundaryComplex n A).space \ (boundaryComplex n K).space) := by
  intro n
  induction n with
  | zero =>
      intro E _ _ _ K A _ _ hK hA _hAK
      exact inter_closure_aux_zero K A hK hA _hAK
  | succ m ih =>
      intro E _ _ _ K A _ _ hK hA hAK
      classical
      apply Subset.antisymm
      · rintro x ⟨hxA, hxR⟩
        obtain ⟨R, hR, hRfin, hxRvertex⟩ := exists_isSubdivision_singleton_mem K (hAK hxA)
        let _ : Finite R.faces := hRfin.to_subtype
        obtain ⟨T, hT, hTfin, hTA⟩ := exists_isSubdivision_restrict_isSubdivision R A
          (hR.space_eq.symm ▸ hAK)
        let _ : Finite T.faces := hTfin.to_subtype
        let B := restrict T A.space
        let C := subcomplexGeneratedBy T B.facesᶜ
        let _ : Finite B.faces := (restrict_faces_finite T A.space).to_subtype
        have hBT := restrict_faces_subset T A.space
        have hxT : {x} ∈ T.faces := hT.singleton_mem hxRvertex
        have hxB : {x} ∈ B.faces := ⟨hxT, by simpa using hxA⟩
        have hCspace : C.space = closure (K.space \ A.space) := by
          rw [show C = subcomplexGeneratedBy T B.facesᶜ from rfl,
            ← closure_space_sdiff_space_eq_subcomplexGeneratedBy T T B Subset.rfl hBT,
            hTA.space_eq, hT.space_eq, hR.space_eq]
        have hxC : {x} ∈ C.faces := mem_faces_of_mem_openSimplex_of_mem_space
          (subcomplexGeneratedBy_faces_subset T B.facesᶜ) hxT (mem_openSimplex_singleton x)
          (hCspace.symm ▸ hxR)
        have hx := vertex_inter_residual_mem_closure_boundary_sdiff (ih := ih) T B
          (hK.of_isSubdivision (hT.trans hR)) (hA.of_isSubdivision hTA) hBT hxB hxC
        rwa [boundaryComplex_space_of_isSubdivision K T hK (hT.trans hR),
          boundaryComplex_space_of_isSubdivision A B hA hTA] at hx
      · let _ : Finite (boundaryComplex (m + 1) A).faces :=
          (boundaryComplex_faces_finite (m + 1) A).to_subtype
        apply closure_minimal _ ((isPolyhedron_space A).isClosed.inter isClosed_closure)
        rintro x ⟨hxB, hxKbd⟩
        refine ⟨boundaryComplex_space_subset (m + 1) A hxB, ?_⟩
        by_contra hxcl
        have hnear : A.space ∈ 𝓝[K.space] x := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxcl)]
            with y hyK hycl
          by_contra hyA
          exact hycl (subset_closure ⟨hyK, hyA⟩)
        exact hxKbd ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K A hK hA hAK
          (boundaryComplex_space_subset (m + 1) A hxB) hnear).mp hxB)



open Classical in
theorem inter_closure_sdiff_eq_closure_boundaryComplex_sdiff {n : ℕ}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hA : IsCombinatorialManifoldWithBoundary n A) (hAK : A.space ⊆ K.space) :
    A.space ∩ closure (K.space \ A.space) =
      closure ((boundaryComplex n A).space \ (boundaryComplex n K).space) :=
  inter_closure_aux n K A hK hA hAK

end DifferentialGeometry.Topology.PiecewiseLinear
