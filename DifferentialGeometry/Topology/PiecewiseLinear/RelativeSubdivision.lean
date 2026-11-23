/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSubcomplexTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexRefinement
public import DifferentialGeometry.Topology.PiecewiseLinear.StellarSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplement

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem regularNeighborhoodIn_space_subset_of_isSubdivision
    {K R : Geometry.SimplicialComplex ℝ E} (hR : IsSubdivision R K) (A : Set E) :
    (regularNeighborhoodIn R A).space ⊆ (regularNeighborhoodIn K A).space := by
  intro x hx
  obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyA⟩, hxs⟩ := (regularNeighborhoodIn R A).mem_space_iff.mp hx
  obtain ⟨u, hu, htu⟩ := hR.exists_face_subset ht
  exact (regularNeighborhoodIn K A).convexHull_subset_space
    ⟨hu, u, hu, Finset.Subset.refl u, y, htu hyt, hyA⟩
      (htu (convexHull_mono (Finset.coe_subset.mpr hst) hxs))

theorem exists_isSubdivision_extension_of_disjoint_with_face_control
    {K A B : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) (hAB : Disjoint A.space B.space)
    {B' : Geometry.SimplicialComplex ℝ E} [Finite B'.faces] (hB' : IsSubdivision B' B) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ B'.faces ⊆ R.faces ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, {v} ∈ B'.faces) → s ∈ B'.faces) ∧
          ∀ s ∈ R.faces, s ∈ B'.faces ∨ ∃ t ∈ K.faces, t ∉ B.faces ∧
            convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  let H := unionComplex A B (fun _ hs _ ht => K.inter_subset_convexHull (hA hs) (hB ht))
  have hAB' : Disjoint A.space B'.space := hB'.space_eq.symm ▸ hAB
  have hcross : ∀ s ∈ A.faces, ∀ t ∈ B'.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    rintro s hs t ht x ⟨hxs, hxt⟩
    exact (Set.disjoint_left.mp hAB' (A.convexHull_subset_space hs hxs)
      (B'.convexHull_subset_space ht hxt)).elim
  let H' := unionComplex A B' hcross
  have hHK : H.faces ⊆ K.faces := fun _ hs => hs.elim (fun h => hA h) (fun h => hB h)
  have hH' : IsSubdivision H' H := by
    refine ⟨?_, ?_⟩
    · exact (unionComplex_space A B' hcross).trans
        ((congrArg (A.space ∪ ·) hB'.space_eq).trans (unionComplex_space A B _).symm)
    · rintro s (hs | hs)
      · exact ⟨s, Or.inl hs, Subset.refl _⟩
      · obtain ⟨t, ht, hst⟩ := hB'.exists_face_subset hs
        exact ⟨t, Or.inr ht, hst⟩
  have hfinA := (Set.toFinite K.faces).subset hA
  have := (unionComplex_faces_finite A B' hcross hfinA (Set.toFinite _)).to_subtype
  let R := relDerived hHK hH' (centroid_mem_openSimplex_of_mem_faces K)
  have hHR : H'.faces ⊆ R.faces := faces_subset_relDerived _ _ _
  refine ⟨R, relDerived_isSubdivision _ _ _, relDerived_faces_finite _ _ _,
    fun _ hs => hHR (Or.inl hs), fun _ hs => hHR (Or.inr hs), ?_, ?_⟩
  · intro s hs hv
    have hsH := mem_faces_of_mem_relDerived_of_forall_singleton_mem hHK hH'
      (centroid_mem_openSimplex_of_mem_faces K) hs (fun v hvs => Or.inr (hv v hvs))
    rcases hsH with hsA | hsB
    · obtain ⟨v, hvs⟩ := A.nonempty_of_mem_faces hsA
      exact (Set.disjoint_left.mp hAB' (A.convexHull_subset_space hsA (subset_convexHull ℝ _ hvs))
        (B'.convexHull_subset_space (hv v hvs) (subset_convexHull ℝ _ (by simp)))).elim
    · exact hsB
  · rintro s ⟨τ, d, h, rfl⟩
    rcases d.eq_empty_or_nonempty with hd | hd
    · subst hd
      rw [Finset.image_empty, Finset.union_empty]
      rcases h.base with hτ | hτ
      · have hne := h.nonempty.resolve_right Finset.not_nonempty_empty
        simp [hτ] at hne
      · rcases hτ with hτA | hτB
        · right
          refine ⟨τ, hA hτA, ?_, Subset.refl _⟩
          intro hτB
          obtain ⟨v, hv⟩ := A.nonempty_of_mem_faces hτA
          exact Set.disjoint_left.mp hAB (A.convexHull_subset_space hτA (subset_convexHull ℝ _ hv))
            (B.convexHull_subset_space hτB (subset_convexHull ℝ _ hv))
        · exact Or.inl hτB
    · obtain ⟨t, ht, htop⟩ := h.flag.exists_top hd
      exact Or.inr ⟨t, h.flag.mem_faces ht, fun htB => h.notMem t ht (Or.inr htB),
        convexHull_min (h.points_subset (centroid_mem_openSimplex_of_mem_faces K) ht htop)
          (convex_convexHull ℝ _)⟩

theorem exists_isSubdivision_extension_of_disjoint
    {K A B : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) (hAB : Disjoint A.space B.space)
    {B' : Geometry.SimplicialComplex ℝ E} [Finite B'.faces] (hB' : IsSubdivision B' B) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ B'.faces ⊆ R.faces ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, {v} ∈ B'.faces) → s ∈ B'.faces := by
  obtain ⟨R, hR, hfin, hAR, hB'R, hfull, -⟩ :=
    exists_isSubdivision_extension_of_disjoint_with_face_control hA hB hAB hB'
  exact ⟨R, hR, hfin, hAR, hB'R, hfull⟩

theorem subset_restrict_compl_space_of_disjoint_regularNeighborhoodIn
    (K A : Geometry.SimplicialComplex ℝ E) {Q : Set E} (hQK : Q ⊆ K.space)
    (hdis : Disjoint (regularNeighborhoodIn K A.space).space Q) :
    Q ⊆ (restrict K A.spaceᶜ).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hQK hx)
  refine (restrict K A.spaceᶜ).convexHull_subset_space ⟨hs, fun y hys hyA => ?_⟩ hxs
  apply Set.disjoint_left.mp hdis ?_ hx
  exact (regularNeighborhoodIn K A.space).convexHull_subset_space
    ⟨hs, s, hs, Finset.Subset.refl s, y, hys, hyA⟩ hxs

theorem exists_isSubdivision_restrict_space_preserving_subcomplex [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {Q : Set E} (hQ : IsPolyhedron Q) (hQK : Q ⊆ K.space)
    (hdis : Disjoint (regularNeighborhoodIn K A.space).space Q) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ (restrict R Q).space = Q := by
  classical
  let B := restrict K A.spaceᶜ
  have := (restrict_faces_finite K A.spaceᶜ).to_subtype
  have hQB := subset_restrict_compl_space_of_disjoint_regularNeighborhoodIn K A hQK hdis
  obtain ⟨B', hB', hfinB', hQ'⟩ := exists_isSubdivision_restrict_space B hQ hQB
  have := hfinB'.to_subtype
  have hAB : Disjoint A.space B.space := by
    rw [Set.disjoint_left]
    exact fun x hx hxb => restrict_space_subset K A.spaceᶜ hxb hx
  obtain ⟨R, hR, hfinR, hAR, hB'R, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hA (restrict_faces_subset K A.spaceᶜ) hAB hB'
  refine ⟨R, hR, hfinR, hAR, Subset.antisymm (restrict_space_subset R Q) ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (restrict B' Q).mem_space_iff.mp (hQ'.symm ▸ hx)
  exact (restrict R Q).convexHull_subset_space ⟨hB'R hs.1, hs.2⟩ hxs

variable [FiniteDimensional ℝ E]

open Classical _root_.Topology in
theorem exists_isSubdivision_restrict_space_preserving_subcomplex_of_mem_nhdsWithin
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {P : Set E} (hP : IsPolyhedron P)
    (hregular : closure (K.space \ closure (K.space \ P)) = P)
    (hnhds : ∀ x ∈ A.space, P ∈ 𝓝[K.space] x) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ (restrict R P).space = P := by
  let Q := closure (K.space \ P)
  have hQ : IsPolyhedron Q := (isPolyhedron_space K).closure_sdiff hP
  have hQK : Q ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hAQ : A.space ⊆ Qᶜ := by
    intro x hx hxQ
    obtain ⟨U, hU, hUP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hnhds x hx)
    obtain ⟨y, hyU, hyK, hyP⟩ := mem_closure_iff_nhds.mp hxQ U hU
    exact hyP (hUP ⟨hyU, hyK⟩)
  obtain ⟨R₀, hR₀, hfin₀, hAR₀, hstar⟩ :=
    exists_isSubdivision_regularNeighborhoodIn_subset_of_isOpen K A hA hQ.isClosed.isOpen_compl hAQ
  let _ : Finite R₀.faces := hfin₀.to_subtype
  have hQR₀ : Q ⊆ R₀.space := hR₀.space_eq.symm ▸ hQK
  have hdis : Disjoint (regularNeighborhoodIn R₀ A.space).space Q :=
    Set.disjoint_left.mpr fun _ hx hy => hstar hx hy
  obtain ⟨R, hR, hfinR, hAR, hRQ⟩ :=
    exists_isSubdivision_restrict_space_preserving_subcomplex R₀ A hAR₀ hQ hQR₀ hdis
  let _ : Finite R.faces := hfinR.to_subtype
  have hRK : IsSubdivision R K := hR.trans hR₀
  have heq : closure (R.space \ Q) = P := by rw [hRK.space_eq]; exact hregular
  refine ⟨R, hRK, hfinR, hAR, ?_⟩
  have h : (restrict R (closure (R.space \ Q))).space = closure (R.space \ Q) := by
    let C := subcomplexGeneratedBy R (restrict R Q).facesᶜ
    have hC : closure (R.space \ Q) = C.space := by
      rw [← hRQ]
      exact closure_space_sdiff_space_eq_subcomplexGeneratedBy R R (restrict R Q)
        Subset.rfl (restrict_faces_subset R Q)
    refine Subset.antisymm (restrict_space_subset R _) ?_
    rw [hC]
    intro x hx
    obtain ⟨s, hs, hxs⟩ := C.mem_space_iff.mp hx
    exact (restrict R C.space).convexHull_subset_space
      ⟨subcomplexGeneratedBy_faces_subset R _ hs, C.convexHull_subset_space hs⟩ hxs
  rwa [heq] at h

end DifferentialGeometry.Topology.PiecewiseLinear
