/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallGluingTwo
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
public import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.SchoenfliesInput
public import DifferentialGeometry.Topology.PiecewiseLinear.SlabFaceTransport

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_prism_ends_union_arc
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {A : Set E} (hA : IsPLBall 1 A) (hAK : A ⊆ (boundaryComplex 2 K).space)
    {a b : ℝ} (hab : a < b) :
    IsPLBall 2 (K.space ×ˢ {a, b} ∪ A ×ˢ Icc a b) := by
  classical
  have hprod := isPLBall_three_prod hK (isPLBall_Icc hab)
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  let B := boundaryComplex 3 R
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 R).to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  have hB : IsCombinatorialManifoldWithBoundary 2 B :=
    (isPLSphere_boundaryComplex_space_of_isPLBall R
        hR).isCombinatorialManifold.isCombinatorialManifoldWithBoundary
  have hboundary : B.space = K.space ×ˢ {a, b} ∪ (boundaryComplex 2 K).space ×ˢ Icc a b :=
    boundaryComplex_space_prism K hK hab R hRspace
  have hAspace : A ⊆ K.space := hAK.trans (boundaryComplex_space_subset 2 K)
  have hbottom : IsPLBall 2 (K.space ×ˢ {a}) :=
    hK.of_isPLHomeomorphOn ((isPolyhedron_space K).isPLHomeomorphOn_prod_const a)
  have htop : IsPLBall 2 (K.space ×ˢ {b}) :=
    hK.of_isPLHomeomorphOn ((isPolyhedron_space K).isPLHomeomorphOn_prod_const b)
  have hband : IsPLBall 2 (A ×ˢ Icc a b) := isPLBall_two_prod hA (isPLBall_Icc hab)
  have hbottomB : K.space ×ˢ {a} ⊆ B.space := by
    rw [hboundary]
    exact fun x hx => Or.inl ⟨hx.1, Or.inl hx.2⟩
  have htopB : K.space ×ˢ {b} ⊆ B.space := by
    rw [hboundary]
    exact fun x hx => Or.inl ⟨hx.1, Or.inr hx.2⟩
  have hbandB : A ×ˢ Icc a b ⊆ B.space := by
    rw [hboundary]
    exact fun x hx => Or.inr ⟨hAK hx.1, hx.2⟩
  have hinter (t : ℝ) (ht : t ∈ Icc a b) :
      (K.space ×ˢ {t}) ∩ (A ×ˢ Icc a b) = A ×ˢ {t} := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy.1, hx.2⟩
    · rintro ⟨hx, hxt⟩
      exact ⟨⟨hAspace hx, hxt⟩, hx, hxt.symm ▸ ht⟩
  have hbottomI : IsPLBall 1 ((K.space ×ˢ {a}) ∩ (A ×ˢ Icc a b)) := by
    rw [hinter a ⟨le_rfl, hab.le⟩]
    exact hA.of_isPLHomeomorphOn (hA.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hfirst := hB.isPLBall_union_of_inter_isPLBall_one hbottom hband hbottomB hbandB hbottomI
  have hmeet : ((K.space ×ˢ {a}) ∪ A ×ˢ Icc a b) ∩ (K.space ×ˢ {b}) = A ×ˢ {b} := by
    ext x
    constructor
    · rintro ⟨hx | hx, hy⟩
      · exact (hab.ne (hx.2.symm.trans hy.2)).elim
      · exact ⟨hx.1, hy.2⟩
    · rintro ⟨hx, hxt⟩
      exact ⟨Or.inr ⟨hx, hxt.symm ▸ ⟨hab.le, le_rfl⟩⟩, hAspace hx, hxt⟩
  have hsecondI : IsPLBall 1 (((K.space ×ˢ {a}) ∪ A ×ˢ Icc a b) ∩ (K.space ×ˢ {b})) := by
    rw [hmeet]
    exact hA.of_isPLHomeomorphOn (hA.isPolyhedron.isPLHomeomorphOn_prod_const b)
  have h := hB.isPLBall_union_of_inter_isPLBall_one hfirst htop
    (union_subset hbottomB hbandB) htopB hsecondI
  have heq : ((K.space ×ˢ {a}) ∪ A ×ˢ Icc a b) ∪ (K.space ×ˢ {b}) =
      K.space ×ˢ {a, b} ∪ A ×ˢ Icc a b := by
    ext x
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc]
    tauto
  rwa [heq] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_slab_patch_of_isFreeDiskCell
    (K A : Geometry.SimplicialComplex ℝ E) (hAK : A.faces ⊆ K.faces)
    {T : Finset E} (hT : T ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    (hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v)
    {L : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (hL : IsPLDiskDecomposition L cells)
    (hboundary : (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ∩ (boundaryComplex 2 L).space =
      (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ∩ A.space)
    (hC : convexHull ℝ (T : Set E) ∩ {x | ℓ x = r} ∈ cells)
    (hfree : IsFreeDiskCell L (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r})) :
    IsPLBall 2 ((convexHull ℝ (T : Set E) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) ∩
      ((A.space ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) ∪ (K.space ∩ {x | ℓ x = a ∨ ℓ x = b}))) := by
  classical
  let _ : Finite L.faces := hL.finite_faces.to_subtype
  let C := convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}
  let J := restrict L C
  let _ : Finite J.faces := (restrict_faces_finite L C).to_subtype
  have hJspace : J.space = C := hL.cell_space C hC
  have hJ : IsPLBall 2 J.space := hJspace.symm ▸ hL.cell_isPLBall C hC
  have hboundarySub := inter_boundaryComplex_space_subset L J
    hL.isPLBall.isCombinatorialManifoldWithBoundary hJ.isCombinatorialManifoldWithBoundary
    (restrict_faces_subset L C)
  have hbandBoundary : C ∩ A.space ⊆ (boundaryComplex 2 J).space := by
    intro x hx
    apply hboundarySub
    exact ⟨hJspace.symm ▸ hx.1, (hboundary.symm.subset hx).2⟩
  have hfreeEq : (boundaryComplex 2 J).space ∩ (boundaryComplex 2 L).space = C ∩ A.space := by
    apply Subset.antisymm
    · intro x hx
      exact hboundary.subset ⟨hJspace.subset (boundaryComplex_space_subset 2 J hx.1), hx.2⟩
    · intro x hx
      exact ⟨hbandBoundary hx, (hboundary.symm.subset hx).2⟩
  have harc : IsPLBall 1 (C ∩ A.space) := by
    change IsPLBall 1 ((boundaryComplex 2 J).space ∩ (boundaryComplex 2 L).space) at hfree
    rwa [hfreeEq] at hfree
  let P := convexHull ℝ (T : Set E) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}
  let B := C ×ˢ {a, b} ∪ (C ∩ A.space) ×ˢ Icc a b
  have hB : IsPLBall 2 B := by
    simpa only [hJspace] using isPLBall_prism_ends_union_arc J hJ harc hbandBoundary hab
  have hBQ : B ⊆ C ×ˢ Icc a b := by
    rintro x (hx | hx)
    · rcases hx.2 with hxa | hxb
      · exact ⟨hx.1, hxa.symm ▸ ⟨le_rfl, hab.le⟩⟩
      · exact ⟨hx.1, hxb.symm ▸ ⟨hab.le, le_rfl⟩⟩
    · exact ⟨hx.1.1, hx.2⟩
  obtain ⟨f, hf, hcontrol⟩ := exists_isPLHomeomorphOn_face_slab_prism K hT ℓ hr hvertices
  have hpreimage : P ∩ f ⁻¹' B = P ∩
      ((A.space ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) ∪ (K.space ∩ {x | ℓ x = a ∨ ℓ x = b})) := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      obtain ⟨hsub, hlow, hhigh⟩ := hcontrol x hx
      refine ⟨hx, ?_⟩
      rcases hfx with hends | hband
      · exact Or.inr ⟨K.convexHull_subset_space hT hx.1,
          hends.2.elim (fun h => Or.inl (hlow.mp h)) (fun h => Or.inr (hhigh.mp h))⟩
      · exact Or.inl ⟨(hsub A hAK).mp hband.1.2, hx.2⟩
    · rintro ⟨hx, hside | hends⟩
      · obtain ⟨hsub, -, -⟩ := hcontrol x hx
        have hy := hf.bijOn.mapsTo hx
        exact ⟨hx, Or.inr ⟨⟨hy.1, (hsub A hAK).mpr hside.1⟩, hy.2⟩⟩
      · obtain ⟨-, hlow, hhigh⟩ := hcontrol x hx
        have hy := hf.bijOn.mapsTo hx
        exact ⟨hx, Or.inl ⟨hy.1,
          hends.2.elim (fun h => Or.inl (hlow.mpr h)) (fun h => Or.inr (hhigh.mpr h))⟩⟩
  have hpoly : IsPolyhedron (P ∩ f ⁻¹' B) := hf.isPolyhedron_preimage hB.isPolyhedron hBQ
  have hrestrict := hf.restrict hpoly inter_subset_left
  have himage : f '' (P ∩ f ⁻¹' B) = B := by
    rw [image_inter_preimage, hf.image_eq, inter_eq_right.mpr hBQ]
  rw [himage] at hrestrict
  have hball := hB.of_isPLHomeomorphOn hrestrict.symm
  rwa [hpreimage] at hball

end DifferentialGeometry.Topology.PiecewiseLinear
