/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.CollarInwardMap
import DifferentialGeometry.Topology.PiecewiseLinear.CollarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.CollarSectorPolyhedron
import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralSeparation
import DifferentialGeometry.Topology.PiecewiseLinear.Boundary.InwardPush

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem exists_inward_collar_data
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    ∃ (W R : Set E) (ρ : E × ℝ → E),
      IsPolyhedron W ∧
      IsPLHomeomorphOn ρ ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 1) W ∧
      (∀ x ∈ (boundaryComplex 3 K).space, ρ (x, 0) = x) ∧
      IsPolyhedron R ∧ W ∪ R = K.space ∧
      Disjoint (boundaryComplex 3 K).space R := by
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB := (isCombinatorialManifold_boundaryComplex K hK).isCombinatorialManifoldWithBoundary
  obtain ⟨W, ρ, R, hW, hWK, hρ, hbottom, -, -, hRfinite, -, hRspace, -, -⟩ :=
    hK.exists_isPLHomeomorphOn_surface_prod_Icc K B hB Subset.rfl
      (a := 0) (b := 1) (by norm_num)
  let _ : Finite R.faces := hRfinite.to_subtype
  have hnhds := hρ.mem_nhdsSetWithin_boundaryComplex K hK (by norm_num) hWK hbottom
  obtain ⟨O, hO, hBO, hOW⟩ := mem_nhdsSetWithin.mp hnhds
  have hKR : K.space \ W ⊆ Oᶜ := by
    rintro x ⟨hxK, hxW⟩ hxO
    exact hxW (hOW ⟨hxO, hxK⟩)
  have hRO : R.space ⊆ Oᶜ := by
    rw [hRspace]
    exact closure_minimal hKR hO.isClosed_compl
  have hBR : Disjoint B.space R.space :=
    Set.disjoint_left.mpr fun x hxB hxR => hRO hxR (hBO hxB)
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hcover : W ∪ R.space = K.space := by
    apply Subset.antisymm (union_subset hWK hRK)
    intro x hx
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · exact Or.inr (hRspace.symm ▸ subset_closure ⟨hx, hxW⟩)
  exact ⟨W, R.space, ρ, hW, by simpa [B] using hρ, by simpa [B] using hbottom,
    isPolyhedron_space R, hcover, by simpa [B] using hBR⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_inward
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {A : Set E}
    (hA : IsPolyhedron A) (hAB : A ⊆ (boundaryComplex 3 K).space) :
    ∃ f : E → E, IsPLHomeomorphOn f K.space (f '' K.space) ∧
      MapsTo f K.space K.space ∧ EqOn f id A ∧
      (∀ x ∈ K.space, f x ∈ (boundaryComplex 3 K).space ↔ x ∈ A) ∧
      f '' K.space ∩ (boundaryComplex 3 K).space = A := by
  obtain ⟨W, R, ρ, hW, hρ, hbottom, hR, hcover, hBR⟩ := exists_inward_collar_data K hK
  exact IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_inward_of_collar K hW hρ hbottom hR hcover hBR hA hAB

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_eqOn_preimage_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P C : Set F} (hP : IsPolyhedron P) (hC : IsPolyhedron C) (hCP : C ⊆ P)
    {f : F → E} (hf : IsPiecewiseAffineOn f P) (hinj : InjOn f P)
    (hmap : MapsTo f P K.space) (hboundary : MapsTo f C (boundaryComplex 3 K).space) :
    ∃ g : F → E, IsPLHomeomorphOn g P (g '' P) ∧ MapsTo g P K.space ∧ EqOn g f C ∧
      P ∩ g ⁻¹' (boundaryComplex 3 K).space = C ∧
      g '' P ∩ (boundaryComplex 3 K).space = f '' C := by
  obtain ⟨W, R, ρ, hW, hρ, hbottom, hR, hcover, hBR⟩ := exists_inward_collar_data K hK
  have hA : IsPolyhedron (f '' C) := hC.image_of_isPiecewiseAffineOn
    (hf.mono_of_isPolyhedron hC hCP) (hinj.mono hCP)
  obtain ⟨q, hq, hqmap, hqfix, hqboundary, -⟩ :=
    IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_inward_of_collar K hW hρ hbottom hR hcover hBR hA
      (image_subset_iff.mpr hboundary)
  have hg : IsPiecewiseAffineOn (q ∘ f) P := by
    have h := hq.isPiecewiseAffineOn.comp hf
    have hinter : P ∩ f ⁻¹' K.space = P := inter_eq_left.mpr hmap
    rwa [hinter] at h
  have hginj : InjOn (q ∘ f) P := hq.bijOn.injOn.comp hinj hmap
  have hfix : EqOn (q ∘ f) f C := fun x hx => hqfix ⟨x, hx, rfl⟩
  have hpre : P ∩ (q ∘ f) ⁻¹' (boundaryComplex 3 K).space = C := by
    apply Subset.antisymm
    · rintro x ⟨hxP, hxB⟩
      obtain ⟨y, hy, hxy⟩ := (hqboundary _ (hmap hxP)).mp hxB
      exact hinj (hCP hy) hxP hxy ▸ hy
    · intro x hx
      refine ⟨hCP hx, ?_⟩
      change (q ∘ f) x ∈ (boundaryComplex 3 K).space
      rw [hfix hx]
      exact hboundary hx
  refine ⟨q ∘ f, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP hg
    ⟨mapsTo_image _ _, hginj, surjOn_image _ _⟩, hqmap.comp hmap, hfix, hpre, ?_⟩
  apply Subset.antisymm
  · rintro y ⟨⟨x, hxP, rfl⟩, hxB⟩
    have hxC := hpre.subset ⟨hxP, hxB⟩
    exact ⟨x, hxC, (hfix hxC).symm⟩
  · rintro y ⟨x, hxC, rfl⟩
    exact ⟨⟨x, hCP hxC, hfix hxC⟩, hboundary hxC⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPiecewiseAffineOn_eqOn_preimage_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P C : Set F} (hP : IsPolyhedron P) (hC : IsPolyhedron C) (hCP : C ⊆ P)
    {f : F → E} (hf : IsPiecewiseAffineOn f P)
    (hmap : MapsTo f P K.space) (hboundary : MapsTo f C (boundaryComplex 3 K).space) :
    ∃ g : F → E, IsPiecewiseAffineOn g P ∧ MapsTo g P K.space ∧ EqOn g f C ∧
      P ∩ g ⁻¹' (boundaryComplex 3 K).space = C ∧
      g '' P ∩ (boundaryComplex 3 K).space = f '' C := by
  obtain ⟨W, R, ρ, hW, hρ, hbottom, hR, hcover, hBR⟩ := exists_inward_collar_data K hK
  have hmap' : MapsTo f P (W ∪ R) := hcover.symm ▸ hmap
  obtain ⟨g, hg, hgmap, hgfix, hgpre⟩ :=
    hρ.exists_piecewiseAffineOn_relative_inward hW hR hBR hbottom
      hP hC hCP hf hmap' hboundary
  rw [hcover] at hgmap
  refine ⟨g, hg, hgmap, hgfix, hgpre, ?_⟩
  apply Subset.antisymm
  · rintro y ⟨⟨x, hxP, rfl⟩, hxB⟩
    have hxC := hgpre.subset ⟨hxP, hxB⟩
    exact ⟨x, hxC, (hgfix hxC).symm⟩
  · rintro y ⟨x, hxC, rfl⟩
    exact ⟨⟨x, hCP hxC, hgfix hxC⟩, hboundary hxC⟩

end DifferentialGeometry.Topology.PiecewiseLinear
