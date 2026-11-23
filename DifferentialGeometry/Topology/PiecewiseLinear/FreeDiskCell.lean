/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.BallDensity
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.SchoenfliesInput

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ E] in
open Classical in
theorem IsPLDiskDecomposition.restrict_cells
    {K : Geometry.SimplicialComplex ℝ E} {cells subcells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) (hsub : subcells ⊆ cells) {U : Set E}
    (hU : U = ⋃ C ∈ subcells, C) (hball : IsPLBall 2 U) :
    IsPLDiskDecomposition (PiecewiseLinear.restrict K U) subcells := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  have hCU (C : Set E) (hC : C ∈ subcells) : C ⊆ U := by
    rw [hU]
    exact subset_iUnion_of_subset C (subset_iUnion_of_subset hC Subset.rfl)
  have hspace : (PiecewiseLinear.restrict K U).space = U := by
    refine Subset.antisymm (restrict_space_subset K U) ?_
    intro x hx
    rw [hU] at hx
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
    have hxR : x ∈ (PiecewiseLinear.restrict K C).space := (h.cell_space C (hsub hC)).symm ▸ hxC
    exact restrict_space_mono (hCU C hC) hxR
  have hrestrict (C : Set E) (hC : C ∈ subcells) :
      PiecewiseLinear.restrict (PiecewiseLinear.restrict K U) C = PiecewiseLinear.restrict K C := by
    rw [restrict_restrict, inter_eq_right.mpr (hCU C hC)]
  refine ⟨restrict_faces_finite K U, hspace.symm ▸ hball,
    fun C hC => h.cell_isPLBall C (hsub hC), ?_, hspace.trans hU, ?_, ?_⟩
  · intro C hC
    rw [hrestrict C hC]
    exact h.cell_space C (hsub hC)
  · intro C hC D hD hne
    rw [hrestrict C hC]
    exact h.inter_subset_boundary C (hsub hC) D (hsub hD) hne
  · intro C hC D hD hne hnonempty
    exact h.inter_isPLBall C (hsub hC) D (hsub hD) hne hnonempty

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
open Classical in
theorem IsPLDiskDecomposition.of_isSubdivision
    {K R : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) (hR : IsSubdivision R K) (hfin : R.faces.Finite) :
    IsPLDiskDecomposition R cells := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  let _ : Finite R.faces := hfin.to_subtype
  have hsub (C : Set E) (hC : C ∈ cells) :
      IsSubdivision (restrict R C) (restrict K C) := by
    have hs := hR.restrict (restrict K C) (restrict_faces_subset K C)
    rwa [h.cell_space C hC] at hs
  refine ⟨hfin, hR.space_eq.symm ▸ h.isPLBall, h.cell_isPLBall,
    fun C hC => (hsub C hC).space_eq.trans (h.cell_space C hC),
    hR.space_eq.trans h.space_eq, ?_, h.inter_isPLBall⟩
  intro C hC D hD hne
  let _ : Finite (restrict K C).faces := (restrict_faces_finite K C).to_subtype
  let _ : Finite (restrict R C).faces := (restrict_faces_finite R C).to_subtype
  rw [boundaryComplex_space_of_isSubdivision (restrict K C) (restrict R C)
    ((h.cell_space C hC).symm ▸ (h.cell_isPLBall C hC)).isCombinatorialManifoldWithBoundary
    (hsub C hC)]
  exact h.inter_subset_boundary C hC D hD hne

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
open Classical in
theorem IsPLDiskDecomposition.isFreeDiskCell_iff_of_isSubdivision
    {K R : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) (hR : IsSubdivision R K) (hfin : R.faces.Finite)
    {C : Set E} (hC : C ∈ cells) : IsFreeDiskCell R C ↔ IsFreeDiskCell K C := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  let _ : Finite R.faces := hfin.to_subtype
  let _ : Finite (restrict K C).faces := (restrict_faces_finite K C).to_subtype
  let _ : Finite (restrict R C).faces := (restrict_faces_finite R C).to_subtype
  have hs := hR.restrict (restrict K C) (restrict_faces_subset K C)
  rw [h.cell_space C hC] at hs
  unfold IsFreeDiskCell
  rw [boundaryComplex_space_of_isSubdivision K R h.isPLBall.isCombinatorialManifoldWithBoundary hR,
    boundaryComplex_space_of_isSubdivision (restrict K C) (restrict R C)
      ((h.cell_space C hC).symm ▸ (h.cell_isPLBall C hC)).isCombinatorialManifoldWithBoundary hs]

open Classical in
theorem IsPLDiskDecomposition.image
    {K : Geometry.SimplicialComplex ℝ E} {L : Geometry.SimplicialComplex ℝ F}
    {cells : Finset (Set E)} (h : IsPLDiskDecomposition K cells)
    (hL : L.faces.Finite) {f : E → F} (hf : IsPLHomeomorphOn f K.space L.space)
    (hcell : ∀ C ∈ cells, (restrict L (f '' C)).space = f '' C) :
    IsPLDiskDecomposition L (cells.image (fun C => f '' C)) := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  let _ : Finite L.faces := hL.to_subtype
  have hmap (C : Set E) (hC : C ∈ cells) :
      IsPLHomeomorphOn f (restrict K C).space (restrict L (f '' C)).space := by
    rw [h.cell_space C hC, hcell C hC]
    exact hf.restrict (h.cell_isPLBall C hC).isPolyhedron (h.cell_subset hC)
  have hbd (C : Set E) (hC : C ∈ cells) :
      (boundaryComplex 2 (restrict L (f '' C))).space =
        f '' (boundaryComplex 2 (restrict K C)).space := by
    let _ : Finite (restrict K C).faces := (restrict_faces_finite K C).to_subtype
    let _ : Finite (restrict L (f '' C)).faces := (restrict_faces_finite L (f '' C)).to_subtype
    exact boundaryComplex_space_of_isPLHomeomorphOn (restrict K C) (restrict L (f '' C))
      ((h.cell_space C hC).symm ▸ (h.cell_isPLBall C hC)).isCombinatorialManifoldWithBoundary
      (hmap C hC)
  refine ⟨hL, h.isPLBall.of_isPLHomeomorphOn hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    exact (h.cell_isPLBall D hD).of_isPLHomeomorphOn
      (hf.restrict (h.cell_isPLBall D hD).isPolyhedron (h.cell_subset hD))
  · intro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    exact hcell D hD
  · rw [← hf.bijOn.image_eq, h.space_eq]
    simp only [image_iUnion]
    ext y
    simp only [mem_iUnion, mem_image, Finset.mem_image]
    constructor
    · rintro ⟨C, hC, x, hx, rfl⟩
      exact ⟨f '' C, ⟨C, hC, rfl⟩, x, hx, rfl⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, x, hx, rfl⟩
      exact ⟨C, hC, x, hx, rfl⟩
  · intro C hC D hD hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hD
    have hAB : A ≠ B := fun heq => hne (heq ▸ rfl)
    rw [← hf.bijOn.injOn.image_inter (h.cell_subset hA) (h.cell_subset hB), hbd A hA]
    exact image_mono (h.inter_subset_boundary A hA B hB hAB)
  · intro C hC D hD hne hCD
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hD
    have hAB : A ≠ B := fun heq => hne (heq ▸ rfl)
    rw [← hf.bijOn.injOn.image_inter (h.cell_subset hA) (h.cell_subset hB)] at hCD ⊢
    have hpoly := (h.cell_isPLBall A hA).isPolyhedron.inter (h.cell_isPLBall B hB).isPolyhedron
    have hmapAB := hf.restrict hpoly (inter_subset_left.trans (h.cell_subset hA))
    rcases h.inter_isPLBall A hA B hB hAB hCD.of_image with hball | hball
    · exact Or.inl (hball.of_isPLHomeomorphOn hmapAB)
    · exact Or.inr (hball.of_isPLHomeomorphOn hmapAB)

open Classical in
theorem IsPLDiskDecomposition.isFreeDiskCell_image_iff
    {K : Geometry.SimplicialComplex ℝ E} {L : Geometry.SimplicialComplex ℝ F}
    {cells : Finset (Set E)} (h : IsPLDiskDecomposition K cells)
    (hL : L.faces.Finite) {f : E → F} (hf : IsPLHomeomorphOn f K.space L.space)
    {C : Set E} (hC : C ∈ cells) (hcell : (restrict L (f '' C)).space = f '' C) :
    IsFreeDiskCell L (f '' C) ↔ IsFreeDiskCell K C := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  let _ : Finite L.faces := hL.to_subtype
  let _ : Finite (restrict K C).faces := (restrict_faces_finite K C).to_subtype
  let _ : Finite (restrict L (f '' C)).faces := (restrict_faces_finite L (f '' C)).to_subtype
  have hmap : IsPLHomeomorphOn f (restrict K C).space (restrict L (f '' C)).space := by
    rw [h.cell_space C hC, hcell]
    exact hf.restrict (h.cell_isPLBall C hC).isPolyhedron (h.cell_subset hC)
  have hbd := boundaryComplex_space_of_isPLHomeomorphOn (restrict K C) (restrict L (f '' C))
    ((h.cell_space C hC).symm ▸ (h.cell_isPLBall C hC)).isCombinatorialManifoldWithBoundary hmap
  have hCK : (boundaryComplex 2 (restrict K C)).space ⊆ K.space :=
    (boundaryComplex_space_subset 2 (restrict K C)).trans
      ((h.cell_space C hC).subset.trans (h.cell_subset hC))
  unfold IsFreeDiskCell
  rw [hbd, boundaryComplex_space_of_isPLHomeomorphOn K L
      h.isPLBall.isCombinatorialManifoldWithBoundary hf,
    ← hf.bijOn.injOn.image_inter hCK (boundaryComplex_space_subset 2 K)]
  let _ : Finite (boundaryComplex 2 K).faces :=
    (h.finite_faces.subset (boundaryComplex_faces_subset 2 K)).to_subtype
  let _ : Finite (boundaryComplex 2 (restrict K C)).faces :=
    ((restrict_faces_finite K C).subset (boundaryComplex_faces_subset 2 (restrict K C))).to_subtype
  have hpoly : IsPolyhedron ((boundaryComplex 2 (restrict K C)).space ∩
      (boundaryComplex 2 K).space) := (isPolyhedron_space _).inter (isPolyhedron_space _)
  have hmapI := hf.restrict hpoly (inter_subset_left.trans hCK)
  exact ⟨fun hb => hb.of_isPLHomeomorphOn hmapI.symm,
    fun hb => hb.of_isPLHomeomorphOn hmapI⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
open Classical in
theorem IsPLDiskDecomposition.card_image
    {K : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) {f : E → F} (hf : InjOn f K.space) :
    (cells.image (fun C => f '' C)).card = cells.card := by
  apply Finset.card_image_iff.mpr
  intro C hC D hD heq
  exact (hf.image_eq_image_iff (h.cell_subset hC) (h.cell_subset hD)).mp heq

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
open Classical in
theorem IsPLDiskDecomposition.exists_planar_image
    {K : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) :
    ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (f : E → EuclideanSpace ℝ (Fin 2)),
      L.faces.Finite ∧ IsPLHomeomorphOn f K.space L.space ∧
      IsPLDiskDecomposition L (cells.image (fun C => f '' C)) ∧
      (cells.image (fun C => f '' C)).card = cells.card ∧
      ∀ C ∈ cells, IsFreeDiskCell L (f '' C) ↔ IsFreeDiskCell K C := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  obtain ⟨A, Q, φ, ψ, hA, hAfin, hQfin, _, hiso⟩ :=
    exists_isSubdivision_isGlueIso_planar K h.isPLBall
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  let f := simplicialMap A φ
  have hf : IsPLHomeomorphOn f K.space Q.space := by
    rw [← hA.space_eq]
    exact hiso.isPLHomeomorphOn
  obtain ⟨L, hL, hLfin, hcells⟩ := exists_isSubdivision_subcomplexes Q
    (fun C : cells => f '' C.1)
    (fun C => (h.cell_isPLBall C.1 C.2).isPolyhedron.image_of_isPiecewiseAffineOn
      (hf.isPiecewiseAffineOn.mono_of_isPolyhedron (h.cell_isPLBall C.1 C.2).isPolyhedron
        (h.cell_subset C.2)) (hf.bijOn.injOn.mono (h.cell_subset C.2)))
    (fun C => (image_mono (h.cell_subset C.2)).trans hf.bijOn.image_eq.subset)
  have hfL : IsPLHomeomorphOn f K.space L.space := hL.space_eq.symm ▸ hf
  have hcell (C : Set E) (hC : C ∈ cells) : (restrict L (f '' C)).space = f '' C :=
    restrict_space_of_eq_biUnion L (f '' C) (hcells ⟨C, hC⟩)
  exact ⟨L, f, hLfin, hfL, h.image hLfin hfL hcell, h.card_image hf.bijOn.injOn,
    fun C hC => h.isFreeDiskCell_image_iff hLfin hfL hC (hcell C hC)⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
  {cells : Finset (Set (EuclideanSpace ℝ (Fin 2)))}

open Classical in
theorem IsPLDiskDecomposition.boundary_cell_eq_frontier
    (h : IsPLDiskDecomposition K cells) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : C ∈ cells) : (@boundaryComplex _ _ _ (Classical.decEq _) 2 (restrict K C)).space =
        frontier C := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  let _ : Finite (restrict K C).faces := (restrict_faces_finite K C).to_subtype
  have hball : IsPLBall 2 (restrict K C).space := (h.cell_space C hC).symm ▸ h.cell_isPLBall C hC
  rw [← frontier_space_eq_boundaryComplex_space hball.isCombinatorialManifoldWithBoundary,
    h.cell_space C hC]

theorem IsPLDiskDecomposition.frontier_inter_cell
    (h : IsPLDiskDecomposition K cells) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : C ∈ cells) : frontier K.space ∩ C = frontier K.space ∩ frontier C := by
  refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩)
    (inter_subset_inter_right _ ((frontier_subset_closure.trans
      (h.cell_isPLBall C hC).isPolyhedron.isClosed.closure_eq.subset)))
  refine ⟨subset_closure hx.2, fun hxint => hx.1.2 (interior_mono (h.cell_subset hC) hxint)⟩

open Classical in
theorem IsPLDiskDecomposition.isFreeDiskCell_iff_isPLBall_frontier_inter
    (h : IsPLDiskDecomposition K cells) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : C ∈ cells) : IsFreeDiskCell K C ↔ IsPLBall 1 (frontier K.space ∩ C) := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  unfold IsFreeDiskCell
  rw [h.boundary_cell_eq_frontier hC,
    ← frontier_space_eq_boundaryComplex_space h.isPLBall.isCombinatorialManifoldWithBoundary,
    inter_comm, ← h.frontier_inter_cell hC]

theorem IsPLDiskDecomposition.disjoint_interior_cell
    (h : IsPLDiskDecomposition K cells) {C D : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : C ∈ cells) (hD : D ∈ cells) (hne : C ≠ D) : Disjoint (interior C) D := by
  rw [disjoint_left]
  intro x hxC hxD
  have hx := h.inter_subset_boundary C hC D hD hne ⟨interior_subset hxC, hxD⟩
  rw [h.boundary_cell_eq_frontier hC] at hx
  exact hx.2 hxC

theorem IsPLDiskDecomposition.not_cell_subset_cell
    (h : IsPLDiskDecomposition K cells) {C D : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : C ∈ cells) (hD : D ∈ cells) (hne : C ≠ D) : ¬C ⊆ D := by
  intro hsub
  obtain ⟨x, hx⟩ := (h.cell_isPLBall C hC).interior_nonempty
  exact disjoint_left.mp (h.disjoint_interior_cell hC hD hne) hx (hsub (interior_subset hx))

theorem IsPLDiskDecomposition.cell_ne_space
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ cells) : C ≠ K.space := by
  obtain ⟨A, B, hA, hB, hAB⟩ := Finset.one_lt_card_iff.mp hmore
  obtain ⟨D, hD, hDC⟩ : ∃ D ∈ cells, D ≠ C := by
    by_cases hAC : A = C
    · exact ⟨B, hB, hAC ▸ hAB.symm⟩
    · exact ⟨A, hA, hAC⟩
  intro heq
  exact h.not_cell_subset_cell hD hC hDC (heq.symm ▸ h.cell_subset hD)

theorem IsPLDiskDecomposition.frontier_cell_ne
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ cells) : frontier C ≠ frontier K.space := by
  intro heq
  have hball := h.cell_isPLBall C hC
  apply h.cell_ne_space hmore hC
  rw [← hball.closure_interior, ← h.isPLBall.closure_interior,
    hball.interior_eq_inside_frontier, h.isPLBall.interior_eq_inside_frontier, heq]

theorem IsPLDiskDecomposition.not_frontier_cell_subset
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ cells) : ¬frontier C ⊆ frontier K.space := by
  intro hsub
  exact h.frontier_cell_ne hmore hC (_root_.Schoenflies.IsJordanCurve.eq_of_subset
    (isJordanCurve_of_isPLSphere_one (h.cell_isPLBall C hC).isPLSphere_frontier)
    (isJordanCurve_of_isPLSphere_one h.isPLBall.isPLSphere_frontier) hsub)

theorem IsPLDiskDecomposition.not_frontier_subset_cell
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ cells) : ¬frontier K.space ⊆ C := by
  intro hsub
  have hsub' : frontier K.space ⊆ frontier C := by
    intro x hx
    exact ((h.frontier_inter_cell hC).subset ⟨hx, hsub hx⟩).2
  exact h.frontier_cell_ne hmore hC (_root_.Schoenflies.IsJordanCurve.eq_of_subset
    (isJordanCurve_of_isPLSphere_one h.isPLBall.isPLSphere_frontier)
    (isJordanCurve_of_isPLSphere_one (h.cell_isPLBall C hC).isPLSphere_frontier) hsub').symm

open Classical in
theorem IsPLDiskDecomposition.exists_cell_ne_with_nontrivial_frontier_inter
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card)
    {C₀ : Set (EuclideanSpace ℝ (Fin 2))} (hC₀ : C₀ ∈ cells) :
    ∃ C ∈ cells, C ≠ C₀ ∧ (frontier K.space ∩ C).Nontrivial := by
  by_contra hnone
  have hfinite (C : Set (EuclideanSpace ℝ (Fin 2))) (hC : C ∈ cells.erase C₀) :
      (frontier K.space ∩ C).Finite := by
    have hc := Finset.mem_erase.mp hC
    exact (Set.not_nontrivial_iff.mp fun htr => hnone ⟨C, hc.2, hc.1, htr⟩).finite
  let F := ⋃ C ∈ cells.erase C₀, frontier K.space ∩ C
  have hF : F.Finite := Set.Finite.biUnion (cells.erase C₀).finite_toSet hfinite
  have hsub : frontier K.space \ F ⊆ C₀ := by
    intro x hx
    have hxK : x ∈ K.space := h.isPLBall.isPolyhedron.isClosed.closure_eq ▸ frontier_subset_closure
        hx.1
    rw [h.space_eq] at hxK
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hxK
    by_cases hCC₀ : C = C₀
    · exact hCC₀ ▸ hxC
    · exact (hx.2 (mem_iUnion₂.mpr ⟨C, Finset.mem_erase.mpr ⟨hCC₀, hC⟩, hx.1, hxC⟩)).elim
  obtain ⟨J, hJ⟩ := exists_polygonalCircle_of_isPLSphere_one h.isPLBall.isPLSphere_frontier
  apply h.not_frontier_subset_cell hmore hC₀
  intro x hx
  have hcl : x ∈ closure (frontier K.space \ F) := by
    rw [← hJ]
    exact J.carrier_subset_closure_sdiff_finite hF (hJ.symm ▸ hx)
  exact closure_minimal hsub (h.cell_isPLBall C₀ hC₀).isPolyhedron.isClosed hcl

theorem IsPLDiskDecomposition.exists_two_cells_with_nontrivial_frontier_inter
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card) :
    ∃ C ∈ cells, ∃ D ∈ cells, C ≠ D ∧ (frontier K.space ∩ C).Nontrivial ∧
      (frontier K.space ∩ D).Nontrivial := by
  obtain ⟨C₀, hC₀⟩ := h.cells_nonempty
  obtain ⟨C, hC, _, htrC⟩ := h.exists_cell_ne_with_nontrivial_frontier_inter hmore hC₀
  obtain ⟨D, hD, hDC, htrD⟩ := h.exists_cell_ne_with_nontrivial_frontier_inter hmore hC
  exact ⟨C, hC, D, hD, hDC.symm, htrC, htrD⟩

theorem IsPLDiskDecomposition.finite_frontier_inter_cells_of_subset
    (h : IsPLDiskDecomposition K cells) {C D U : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : C ∈ cells) (hD : D ∈ cells) (hne : C ≠ D) (hCU : C ⊆ U) (hDU : D ⊆ U) :
    (frontier U ∩ (C ∩ D)).Finite := by
  by_cases hI : (C ∩ D).Nonempty
  · rcases h.inter_isPLBall C hC D hD hne hI with hpoint | harc
    · obtain ⟨p, hp⟩ := isPLBall_zero_iff.mp hpoint
      exact (hp.symm ▸ Set.toFinite ({p} : Set (EuclideanSpace ℝ (Fin 2)))).subset
          inter_subset_right
    · have hIC : C ∩ D ⊆ frontier C := by
        rw [← h.boundary_cell_eq_frontier hC]
        exact h.inter_subset_boundary C hC D hD hne
      have hID : C ∩ D ⊆ frontier D := by
        rw [← h.boundary_cell_eq_frontier hD, inter_comm]
        exact h.inter_subset_boundary D hD C hC hne.symm
      have hfinite := (isPLBall_union_and_finite_frontier_inter
        (h.cell_isPLBall C hC) (h.cell_isPLBall D hD) harc hIC hID).2
      apply hfinite.subset
      rintro x ⟨hxU, hxI⟩
      exact ⟨⟨subset_closure (Or.inl hxI.1), fun hxint =>
        hxU.2 (interior_mono (union_subset hCU hDU) hxint)⟩, hxI⟩
  · have hempty : C ∩ D = ∅ := Set.not_nonempty_iff_eq_empty.mp hI
    rw [hempty, inter_empty]
    exact Set.finite_empty

theorem IsPLDiskDecomposition.isFreeDiskCell_of_frontier_subset_union
    (h : IsPLDiskDecomposition K cells) {C D U : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : C ∈ cells) (hD : D ∈ cells) (hne : C ≠ D)
    (hCU : C ⊆ U) (hDU : D ⊆ U) (hUK : U ⊆ K.space)
    (hfront : frontier U ⊆ frontier K.space ∪ C) (hfree : IsPLBall 1 (frontier U ∩ D)) :
    IsFreeDiskCell K D := by
  have hfinite := h.finite_frontier_inter_cells_of_subset hC hD hne hCU hDU
  have houter : frontier U ∩ D ⊆ frontier K.space := by
    apply (hfree.subset_closure_sdiff_finite hfinite).trans
    apply closure_minimal _ isClosed_frontier
    rintro x ⟨hx, hxnot⟩
    exact (hfront hx.1).resolve_right fun hxC => hxnot ⟨hx.1, hxC, hx.2⟩
  have heq : frontier K.space ∩ D = frontier U ∩ D := by
    refine Subset.antisymm (fun x hx => ⟨?_, hx.2⟩) (fun x hx => ⟨houter hx, hx.2⟩)
    exact ⟨subset_closure (hDU hx.2), fun hxint => hx.1.2 (interior_mono hUK hxint)⟩
  apply (h.isFreeDiskCell_iff_isPLBall_frontier_inter hD).mpr
  rwa [heq]

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLBall_pair_inter_eq_of_frontier_inter
    {C D : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPLBall 2 C) (hD : IsPLBall 2 D)
    (hCD : C ⊆ D) (htrace : (frontier C ∩ frontier D).Nontrivial)
    (hbad : ¬frontier C ⊆ frontier D) (hnotfree : ¬IsPLBall 1 (frontier D ∩ C)) :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 2 U ∧ IsPLBall 2 V ∧ U ∪ V = D ∧ U ∩ V = C ∧
      U ≠ D ∧ V ≠ D ∧ C ≠ U ∧ C ≠ V ∧
      frontier U ⊆ frontier D ∪ C ∧ frontier V ⊆ frontier D ∪ C ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsPLBall 2 E → E ⊆ D →
        Disjoint (interior E) C → E ⊆ U ∨ E ⊆ V := by
  obtain ⟨A, p, q, hA, hAC, hcut⟩ :=
    exists_isCrosscut_subset_frontier_of_isPLBall_two hC hD hCD htrace hbad
  have hAC' : A ⊆ C := hAC.trans hC.isPolyhedron.isClosed.frontier_subset
  obtain ⟨U, V, hU, hV, hunion, hinter, hfU, hfV, hAU, hAV, htrU, htrV, hside⟩ :=
    exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut hD hA hcut
  have hCA : Disjoint (interior C) A := by
    rw [disjoint_left]
    exact fun x hx hxA => (hAC hxA).2 hx
  obtain ⟨U, V, hU, hV, hunion, hinter, hfU, hfV, hAV, htrU, hCU, hside⟩ :
      ∃ U V : Set (EuclideanSpace ℝ (Fin 2)),
        IsPLBall 2 U ∧ IsPLBall 2 V ∧ U ∪ V = D ∧ U ∩ V = A ∧
        frontier U ⊆ frontier D ∪ A ∧ frontier V ⊆ frontier D ∪ A ∧
        A ⊆ frontier V ∧ IsPLBall 1 (U ∩ frontier D) ∧ C ⊆ U ∧
        ∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsPLBall 2 E → E ⊆ D →
          Disjoint (interior E) A → E ⊆ U ∨ E ⊆ V := by
    rcases hside C hC hCD hCA with hCU | hCV
    · exact ⟨U, V, hU, hV, hunion, hinter, hfU, hfV, hAV, htrU, hCU, hside⟩
    · refine ⟨V, U, hV, hU, (union_comm V U).trans hunion,
        (inter_comm V U).trans hinter, hfV, hfU, hAU, htrV, hCV, ?_⟩
      exact fun E hE hED hEA => (hside E hE hED hEA).symm
  have hUD : U ⊆ D := hunion ▸ subset_union_left
  have hVD : V ⊆ D := hunion ▸ subset_union_right
  have hCV : C ∩ V = A := by
    refine Subset.antisymm ((inter_subset_inter_left V hCU).trans hinter.subset) ?_
    exact fun x hx => ⟨hAC' hx, (hinter.symm.subset hx).2⟩
  have hball : IsPLBall 2 (C ∪ V) :=
    (isPLBall_union_and_finite_frontier_inter hC hV (hCV.symm ▸ hA)
      (hCV.symm ▸ hAC) (hCV.symm ▸ hAV)).1
  have hVnotU : ¬V ⊆ U := by
    intro hVU
    obtain ⟨x, hx⟩ := hV.interior_nonempty
    have hxA : x ∈ A := hinter ▸ ⟨hVU (interior_subset hx), interior_subset hx⟩
    exact (hAV hxA).2 hx
  have hCneU : C ≠ U := by
    intro heq
    apply hnotfree
    simpa only [← heq, inter_comm] using htrU
  have hmeet : U ∩ (C ∪ V) = C := by
    rw [inter_union_distrib_left, inter_eq_right.mpr hCU, hinter, union_eq_left.mpr hAC']
  refine ⟨U, C ∪ V, hU, hball, ?_, hmeet, ?_, ?_, hCneU, ?_, ?_, ?_, ?_⟩
  · rw [← union_assoc, union_eq_left.mpr hCU, hunion]
  · exact fun heq => hVnotU (heq.symm ▸ hVD)
  · intro heq
    apply hCneU
    apply Subset.antisymm hCU
    intro x hx
    exact hmeet.subset ⟨hx, heq.symm ▸ hUD hx⟩
  · intro heq
    exact hVnotU (subset_union_right.trans (heq.symm.subset.trans hCU))
  · exact hfU.trans (union_subset_union_right _ hAC')
  · apply (frontier_union_subset C V).trans
    refine union_subset (inter_subset_left.trans
      (hC.isPolyhedron.isClosed.frontier_subset.trans subset_union_right)) ?_
    exact inter_subset_right.trans (hfV.trans (union_subset_union_right _ hAC'))
  · intro E hE hED hEC
    exact (hside E hE hED (hEC.mono_right hAC')).imp_right fun hEV => hEV.trans subset_union_right

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLDiskDecomposition.eq_biUnion_filter_of_union_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) {C U V : Set E}
    (hC : C ∈ cells) (hunion : U ∪ V = K.space) (hinter : U ∩ V = C)
    (hside : ∀ E ∈ cells, E ⊆ U ∨ E ⊆ V) :
    U = ⋃ E ∈ cells.filter (fun E => E ⊆ U), E := by
  have hCU : C ⊆ U := hinter.symm.subset.trans inter_subset_left
  apply Subset.antisymm
  · intro x hx
    have hxK : x ∈ K.space := hunion ▸ Or.inl hx
    rw [h.space_eq] at hxK
    obtain ⟨E, hE, hxE⟩ := mem_iUnion₂.mp hxK
    rcases hside E hE with hEU | hEV
    · exact mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hE, hEU⟩, hxE⟩
    · exact mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hCU⟩,
        hinter.subset ⟨hx, hEV hxE⟩⟩
  · intro x hx
    obtain ⟨E, hE, hxE⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hE).2 hxE

private theorem exists_two_free_disk_cells_planar
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {cells : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card) :
    ∃ C ∈ cells, ∃ D ∈ cells, C ≠ D ∧ IsFreeDiskCell K C ∧ IsFreeDiskCell K D := by
  classical
  induction cells using Finset.strongInductionOn generalizing K with
  | _ cells ih =>
    by_cases hall : ∀ C ∈ cells, (frontier K.space ∩ C).Nontrivial → IsFreeDiskCell K C
    · obtain ⟨C, hC, D, hD, hne, htrC, htrD⟩ := h.exists_two_cells_with_nontrivial_frontier_inter
        hmore
      exact ⟨C, hC, D, hD, hne, hall C hC htrC, hall D hD htrD⟩
    · push Not at hall
      obtain ⟨C, hC, htr, hnotfree⟩ := hall
      have htr' : (frontier C ∩ frontier K.space).Nontrivial := by
        rw [h.frontier_inter_cell hC, inter_comm] at htr
        exact htr
      obtain ⟨U, V, hU, hV, hunion, hinter, hUne, hVne, hCneU, hCneV, hfU, hfV, hsplit⟩ :=
        exists_isPLBall_pair_inter_eq_of_frontier_inter (h.cell_isPLBall C hC) h.isPLBall
          (h.cell_subset hC) htr' (h.not_frontier_cell_subset hmore hC)
          (mt (h.isFreeDiskCell_iff_isPLBall_frontier_inter hC).mpr hnotfree)
      have hCU : C ⊆ U := hinter.symm.subset.trans inter_subset_left
      have hCV : C ⊆ V := hinter.symm.subset.trans inter_subset_right
      have hUK : U ⊆ K.space := hunion ▸ subset_union_left
      have hVK : V ⊆ K.space := hunion ▸ subset_union_right
      have hside (E : Set (EuclideanSpace ℝ (Fin 2))) (hE : E ∈ cells) : E ⊆ U ∨ E ⊆ V := by
        by_cases hEC : E = C
        · exact Or.inl (hEC.symm ▸ hCU)
        · exact hsplit E (h.cell_isPLBall E hE) (h.cell_subset hE)
            (h.disjoint_interior_cell hE hC hEC)
      let cellsU := cells.filter (fun E => E ⊆ U)
      let cellsV := cells.filter (fun E => E ⊆ V)
      have hcoverU : U = ⋃ E ∈ cellsU, E := h.eq_biUnion_filter_of_union_inter hC hunion hinter
          hside
      have hcoverV : V = ⋃ E ∈ cellsV, E := h.eq_biUnion_filter_of_union_inter hC
        ((union_comm V U).trans hunion) ((inter_comm V U).trans hinter) (fun E hE => (hside E
            hE).symm)
      have hsubU : cellsU ⊆ cells := Finset.filter_subset _ _
      have hsubV : cellsV ⊆ cells := Finset.filter_subset _ _
      have hdecU := h.restrict_cells hsubU hcoverU hU
      have hdecV := h.restrict_cells hsubV hcoverV hV
      have hspaceU : (restrict K U).space = U := hdecU.space_eq.trans hcoverU.symm
      have hspaceV : (restrict K V).space = V := hdecV.space_eq.trans hcoverV.symm
      have hbounds (W : Set (EuclideanSpace ℝ (Fin 2)))
          (hcover : W = ⋃ E ∈ cells.filter (fun E => E ⊆ W), E)
          (hCW : C ⊆ W) (hWne : W ≠ K.space) (hCne : C ≠ W) :
          1 < (cells.filter (fun E => E ⊆ W)).card ∧ cells.filter (fun E => E ⊆ W) ⊂ cells := by
        have hmem : C ∈ cells.filter (fun E => E ⊆ W) := Finset.mem_filter.mpr ⟨hC, hCW⟩
        constructor
        · apply lt_of_not_ge
          intro hsmall
          apply hCne
          apply Subset.antisymm hCW
          intro x hx
          rw [hcover] at hx
          obtain ⟨E, hE, hxE⟩ := mem_iUnion₂.mp hx
          exact (Finset.card_le_one.mp hsmall E hE C hmem) ▸ hxE
        · apply ssubset_iff_subset_ne.mpr
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          apply hWne
          rw [hcover, heq, ← h.space_eq]
      obtain ⟨hmoreU, hltU⟩ := hbounds U hcoverU hCU hUne hCneU
      obtain ⟨hmoreV, hltV⟩ := hbounds V hcoverV hCV hVne hCneV
      have hchoose (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
          (cs : Finset (Set (EuclideanSpace ℝ (Fin 2))))
          (hpair : ∃ A ∈ cs, ∃ B ∈ cs, A ≠ B ∧ IsFreeDiskCell L A ∧ IsFreeDiskCell L B) :
          ∃ E ∈ cs, E ≠ C ∧ IsFreeDiskCell L E := by
        obtain ⟨A, hA, B, hB, hne, hfA, hfB⟩ := hpair
        by_cases hAC : A = C
        · exact ⟨B, hB, hAC ▸ hne.symm, hfB⟩
        · exact ⟨A, hA, hAC, hfA⟩
      obtain ⟨E, hEU, hEC, hfreeE⟩ := hchoose _ _ (ih cellsU hltU hdecU hmoreU)
      obtain ⟨F, hFV, hFC, hfreeF⟩ := hchoose _ _ (ih cellsV hltV hdecV hmoreV)
      have hE : E ∈ cells := hsubU hEU
      have hF : F ∈ cells := hsubV hFV
      have hEU' : E ⊆ U := (Finset.mem_filter.mp hEU).2
      have hFV' : F ⊆ V := (Finset.mem_filter.mp hFV).2
      have hfreeE' : IsFreeDiskCell K E := h.isFreeDiskCell_of_frontier_subset_union
        hC hE hEC.symm hCU hEU' hUK hfU (by
          simpa only [hspaceU] using (hdecU.isFreeDiskCell_iff_isPLBall_frontier_inter hEU).mp
              hfreeE)
      have hfreeF' : IsFreeDiskCell K F := h.isFreeDiskCell_of_frontier_subset_union
        hC hF hFC.symm hCV hFV' hVK hfV (by
          simpa only [hspaceV] using (hdecV.isFreeDiskCell_iff_isPLBall_frontier_inter hFV).mp
              hfreeF)
      refine ⟨E, hE, F, hF, ?_, hfreeE', hfreeF'⟩
      intro heq
      apply h.not_cell_subset_cell hE hC hEC
      intro x hx
      exact hinter.subset ⟨hEU' hx, hFV' (heq ▸ hx)⟩

theorem IsPLDiskDecomposition.exists_two_free_disk_cells
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card) :
    ∃ C ∈ cells, ∃ D ∈ cells, C ≠ D ∧ IsFreeDiskCell K C ∧ IsFreeDiskCell K D := by
  classical
  obtain ⟨L, f, _, _, hL, hcard, hfree⟩ := h.exists_planar_image
  obtain ⟨A, hA, B, hB, hne, hfA, hfB⟩ :=
    exists_two_free_disk_cells_planar hL (hcard.symm ▸ hmore)
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
  exact ⟨C, hC, D, hD, fun heq => hne (heq ▸ rfl),
    (hfree C hC).mp hfA, (hfree D hD).mp hfB⟩

theorem IsPLDiskDecomposition.exists_free_disk_cell_ne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) (hmore : 1 < cells.card) (C₀ : Set E) :
    ∃ C ∈ cells, C ≠ C₀ ∧ IsFreeDiskCell K C := by
  obtain ⟨C, hC, D, hD, hne, hfC, hfD⟩ := h.exists_two_free_disk_cells hmore
  by_cases hCC₀ : C = C₀
  · exact ⟨D, hD, hCC₀ ▸ hne.symm, hfD⟩
  · exact ⟨C, hC, hCC₀, hfC⟩

end DifferentialGeometry.Topology.PiecewiseLinear
