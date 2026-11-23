/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalCircleBicollar
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleNeighborhood

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_bicollar_of_isPLSphere_one
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {J U : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space) (hU : U ∈ 𝓝ˢ[K.space] J) :
    ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧
      W ⊆ K.space \ (boundaryComplex 2 K).space ∧ W ⊆ U ∧ W ∈ 𝓝ˢ[K.space] J ∧
      IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W ∧ ∀ x ∈ J, ρ (x, 0) = x := by
  classical
  let _ : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  obtain ⟨O, hO, hJO, hOU⟩ := mem_nhdsSetWithin.mp hU
  have hJO' : J ⊆ O \ (boundaryComplex 2 K).space := fun x hx =>
    ⟨hJO hx, fun hxB => disjoint_left.mp hBd hx hxB⟩
  obtain ⟨N, _, _, hNK, hNO, hNnhds, H, hH⟩ := exists_annular_neighborhood K hK hor hJ hJK
    (hO.sdiff (isPolyhedron_space (boundaryComplex 2 K)).isClosed) hJO'
  have hJN : J ⊆ N.space := fun x hx => mem_of_mem_nhdsWithin (hJK hx) (hNnhds x hx)
  have hNint : N.space ⊆ K.space \ (boundaryComplex 2 K).space := fun x hx =>
    ⟨hNK hx, (hNO hx).2⟩
  have hNU : N.space ⊆ U := fun x hx => hOU ⟨(hNO hx).1, hNK hx⟩
  let D : Set (Fin 3 → ℝ) := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
  let C : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
  let A := C ×ˢ Icc (0 : ℝ) 1
  let B := D ×ˢ {(0 : ℝ), 1} ∪ A
  let f := Function.invFunOn H A
  have hf : IsPLHomeomorphOn f N.space A := hH.symm
  have hfJ := hf.restrict hJ.isPolyhedron hJN
  have hJ' : IsPLSphere 1 (f '' J) := hJ.of_isPLHomeomorphOn hfJ
  have hD : IsPLBall 2 D := isPLBall_stdSimplex 2
  have hB : IsPLSphere 2 B := by
    simpa only [image_id] using hD.isPolyhedron.isPLHomeomorphOn_id.isPLSphere_prism_boundary
      (by norm_num : (0 : ℝ) < 1)
  obtain ⟨M, hMfin, hMspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite M.faces := hMfin.to_subtype
  have hM : IsPLSphere 2 M.space := hMspace.symm ▸ hB
  have hAM : A ⊆ M.space := subset_union_right.trans hMspace.symm.subset
  have hJ'M : f '' J ⊆ M.space :=
    ((image_mono hJN).trans hf.image_eq.subset).trans hAM
  have hApoint : ∀ y ∈ f '' J, A ∈ 𝓝[M.space] y := by
    rintro y ⟨x, hx, rfl⟩
    exact hf.image_mem_nhdsWithin_of_notMem_boundaryComplex K M hK
      hM.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hAM (hJK hx)
      (fun hxB => disjoint_left.mp hBd hx hxB) (hNnhds x hx)
  have hAnhds : A ∈ 𝓝ˢ[M.space] (f '' J) := by
    have hpre : ((↑) : M.space → (Fin 3 → ℝ) × ℝ) ⁻¹' A ∈
        𝓝ˢ (((↑) : M.space → (Fin 3 → ℝ) × ℝ) ⁻¹' (f '' J)) :=
      mem_nhdsSet_iff_forall.mpr fun x hx =>
        preimage_coe_mem_nhds_subtype.mpr (hApoint x hx)
    have h := mem_nhdsSet_subtype_iff_nhdsSetWithin.mp hpre
    rwa [Subtype.image_preimage_coe, Subtype.image_preimage_coe,
      inter_eq_right.mpr hAM, inter_eq_right.mpr hJ'M] at h
  obtain ⟨V, σ, hV, _, hVA, hVnhds, hσ, hσ0⟩ :=
    hM.exists_bicollar_of_isPLSphere_one hJ' hJ'M hAnhds
  have hHV := hH.restrict hV hVA
  let W := H '' V
  let ρ := H ∘ σ ∘ Prod.map f (id : ℝ → ℝ)
  have hWint : W ⊆ K.space \ (boundaryComplex 2 K).space := by
    rintro y ⟨x, hx, rfl⟩
    exact hNint (hH.bijOn.mapsTo (hVA hx))
  have hWU : W ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    exact hNU (hH.bijOn.mapsTo (hVA hx))
  have hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W :=
    ((hfJ.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hσ).trans hHV
  have hWpoint : ∀ x ∈ J, W ∈ 𝓝[K.space] x := by
    intro x hx
    obtain ⟨O', hO', hJ'O', hO'V⟩ := mem_nhdsSetWithin.mp hVnhds
    have hVpoint : V ∈ 𝓝[M.space] f x :=
      mem_nhdsWithin.mpr ⟨O', hO', hJ'O' (mem_image_of_mem f hx), hO'V⟩
    have h := hHV.image_mem_nhdsWithin_of_isCombinatorialManifold M K
      hM.isCombinatorialManifold hK (hWint.trans sdiff_subset)
      (hJ'M (mem_image_of_mem f hx)) hVpoint
    rwa [hH.bijOn.invOn_invFunOn.2 (hJN hx)] at h
  have hWnhds : W ∈ 𝓝ˢ[K.space] J := by
    have hpre : ((↑) : K.space → E) ⁻¹' W ∈ 𝓝ˢ (((↑) : K.space → E) ⁻¹' J) :=
      mem_nhdsSet_iff_forall.mpr fun x hx => preimage_coe_mem_nhds_subtype.mpr (hWpoint x hx)
    have h := mem_nhdsSet_subtype_iff_nhdsSetWithin.mp hpre
    rwa [Subtype.image_preimage_coe, Subtype.image_preimage_coe,
      inter_eq_right.mpr (hWint.trans sdiff_subset), inter_eq_right.mpr hJK] at h
  refine ⟨W, ρ, hV.image_of_isPiecewiseAffineOn hHV.isPiecewiseAffineOn hHV.bijOn.injOn,
    hWint, hWU, hWnhds, hρ, ?_⟩
  intro x hx
  change H (σ (f x, 0)) = x
  rw [hσ0 _ (mem_image_of_mem f hx)]
  exact hH.bijOn.invOn_invFunOn.2 (hJN hx)

theorem IsCombinatorialManifold.exists_bicollar_of_isPLSphere_one
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    {J U : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) (hU : U ∈ 𝓝ˢ[K.space] J) :
    ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧ W ⊆ K.space ∧ W ⊆ U ∧
      W ∈ 𝓝ˢ[K.space] J ∧ IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W ∧
      ∀ x ∈ J, ρ (x, 0) = x := by
  classical
  have hBd : Disjoint J (boundaryComplex 2 K).space := by
    apply disjoint_left.mpr
    intro x _ hxB
    obtain ⟨s, hs, _⟩ := (boundaryComplex 2 K).mem_space_iff.mp hxB
    rw [hK.boundaryComplex_faces_eq_empty K] at hs
    exact hs.elim
  obtain ⟨W, ρ, hW, hWK, hWU, hWnhds, hρ, hρ0⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_bicollar_of_isPLSphere_one K hor hJ hJK hBd hU
  exact ⟨W, ρ, hW, hWK.trans sdiff_subset, hWU, hWnhds, hρ, hρ0⟩

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem snd_const_prod_pl :
    IsPLHomeomorphOn (Prod.snd : ℝ × ℝ → ℝ) ({0} ×ˢ Icc (-1 : ℝ) 1) (Icc (-1) 1) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    ((isHPolytope_singleton (0 : ℝ)).isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isPiecewiseAffineOn_of_affine_of_isHPolytope (LinearMap.snd ℝ ℝ ℝ).toAffineMap
      ((isHPolytope_singleton (0 : ℝ)).prod isHPolytope_Icc))
  refine ⟨fun _ hx => hx.2, ?_, fun t ht => ⟨(0, t), ⟨rfl, ht⟩, rfl⟩⟩
  intro x hx y hy hxy
  exact Prod.ext (hx.1.trans hy.1.symm) hxy

theorem exists_isPLHomeomorphOn_crossed_bicollars
    {J W₀ W₁ : Set E} {ρ σ : E × ℝ → E} (hJ : IsPolyhedron J)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W₀)
    (hσ : IsPLHomeomorphOn σ (J ×ˢ Icc (-1 : ℝ) 1) W₁)
    (hρ₀ : ∀ x ∈ J, ρ (x, 0) = x) (hσ₀ : ∀ x ∈ J, σ (x, 0) = x)
    (hinter : W₀ ∩ W₁ = J) :
    ∃ H : E × (ℝ × ℝ) → E,
      IsPLHomeomorphOn H
        (J ×ˢ ((Icc (-1 : ℝ) 1 ×ˢ {0}) ∪ ({0} ×ˢ Icc (-1 : ℝ) 1))) (W₀ ∪ W₁) ∧
      (∀ x ∈ J, H (x, 0, 0) = x) ∧
      H '' (J ×ˢ (Icc (-1 : ℝ) 1 ×ˢ {0})) = W₀ ∧
      H '' (J ×ˢ ({0} ×ˢ Icc (-1 : ℝ) 1)) = W₁ := by
  let P₀ := J ×ˢ (Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ))
  let P₁ := J ×ˢ (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)
  have hP₀ : IsPolyhedron P₀ := hJ.prod
    (isHPolytope_Icc.isPolyhedron.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
  have hP₁ : IsPolyhedron P₁ := hJ.prod
    ((isHPolytope_singleton (0 : ℝ)).isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
  have hp₀ : IsPLHomeomorphOn (Prod.map id Prod.fst) P₀ (J ×ˢ Icc (-1 : ℝ) 1) :=
    hJ.isPLHomeomorphOn_id.prodMap
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_fst_prod_const (0 : ℝ))
  have hp₁ := hJ.isPLHomeomorphOn_id.prodMap snd_const_prod_pl
  have hf := hp₀.trans hρ
  have hg := hp₁.trans hσ
  have hfg : EqOn (ρ ∘ Prod.map id Prod.fst) (σ ∘ Prod.map id Prod.snd) (P₀ ∩ P₁) := by
    intro z hz
    have hs : z.2.1 = 0 := hz.2.2.1
    have ht : z.2.2 = 0 := hz.1.2.2
    change ρ (z.1, z.2.1) = σ (z.1, z.2.2)
    rw [hs, ht, hρ₀ z.1 hz.1.1, hσ₀ z.1 hz.1.1]
  have hsurj : SurjOn (ρ ∘ Prod.map id Prod.fst) (P₀ ∩ P₁) (W₀ ∩ W₁) := by
    intro x hx
    have hxJ := hinter.subset hx
    refine ⟨(x, 0, 0), ⟨⟨hxJ, ?_, rfl⟩, ⟨hxJ, rfl, ?_⟩⟩, hρ₀ x hxJ⟩ <;>
      norm_num
  obtain ⟨H, hH, hH₀, hH₁⟩ :=
    exists_isPLHomeomorphOn_union hP₀ hP₁ hf hg hfg hsurj
  refine ⟨H, ?_, ?_, hH₀.image_eq.trans hf.image_eq, hH₁.image_eq.trans hg.image_eq⟩
  · simpa only [prod_union] using hH
  · intro x hx
    exact (hH₀ (show (x, 0, 0) ∈ P₀ from ⟨hx, by norm_num, rfl⟩)).trans (hρ₀ x hx)

open Classical in
theorem exists_crossing_circle_core
    (K₀ K₁ : Geometry.SimplicialComplex ℝ E) [Finite K₀.faces] [Finite K₁.faces]
    (hK₀ : IsCombinatorialManifold 2 K₀) (hK₁ : IsCombinatorialManifold 2 K₁)
    (hor₀ : IsOrientable 2 K₀) (hor₁ : IsOrientable 2 K₁)
    {J U : Set E} (hJ : IsPLSphere 1 J) (hJ₀ : J ⊆ K₀.space) (hJ₁ : J ⊆ K₁.space)
    (hU : IsOpen U) (hJU : J ⊆ U) (htrace : (K₀.space ∩ K₁.space) ∩ U ⊆ J) :
    ∃ (W₀ W₁ : Set E) (H : E × (ℝ × ℝ) → E),
      IsPolyhedron W₀ ∧ IsPolyhedron W₁ ∧ W₀ ∪ W₁ ⊆ U ∧
      W₀ ∈ 𝓝ˢ[K₀.space] J ∧ W₁ ∈ 𝓝ˢ[K₁.space] J ∧ W₀ ∩ W₁ = J ∧
      (W₀ ∪ W₁) ∩ K₀.space = W₀ ∧ (W₀ ∪ W₁) ∩ K₁.space = W₁ ∧
      IsPLHomeomorphOn H
        (J ×ˢ ((Icc (-1 : ℝ) 1 ×ˢ {0}) ∪ ({0} ×ˢ Icc (-1 : ℝ) 1))) (W₀ ∪ W₁) ∧
      (∀ x ∈ J, H (x, 0, 0) = x) ∧
      H '' (J ×ˢ (Icc (-1 : ℝ) 1 ×ˢ {0})) = W₀ ∧
      H '' (J ×ˢ ({0} ×ˢ Icc (-1 : ℝ) 1)) = W₁ := by
  have hUneigh : U ∈ 𝓝ˢ J := mem_nhdsSet_iff_forall.mpr fun x hx => hU.mem_nhds (hJU hx)
  obtain ⟨W₀, ρ, hW₀, hW₀K, hW₀U, hN₀, hρ, hρ₀⟩ :=
    hK₀.exists_bicollar_of_isPLSphere_one K₀ hor₀ hJ hJ₀ (Filter.mem_inf_of_left hUneigh)
  obtain ⟨W₁, σ, hW₁, hW₁K, hW₁U, hN₁, hσ, hσ₀⟩ :=
    hK₁.exists_bicollar_of_isPLSphere_one K₁ hor₁ hJ hJ₁ (Filter.mem_inf_of_left hUneigh)
  have hJW₀ : J ⊆ W₀ := fun x hx => hρ₀ x hx ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
  have hJW₁ : J ⊆ W₁ := fun x hx => hσ₀ x hx ▸ hσ.bijOn.mapsTo ⟨hx, by norm_num⟩
  have hinter : W₀ ∩ W₁ = J := Subset.antisymm
    (fun _ hx => htrace ⟨⟨hW₀K hx.1, hW₁K hx.2⟩, hW₀U hx.1⟩)
    (fun _ hx => ⟨hJW₀ hx, hJW₁ hx⟩)
  obtain ⟨H, hH, hHcore, hH₀, hH₁⟩ :=
    exists_isPLHomeomorphOn_crossed_bicollars hJ.isPolyhedron hρ hσ hρ₀ hσ₀ hinter
  refine ⟨W₀, W₁, H, hW₀, hW₁, union_subset hW₀U hW₁U, hN₀, hN₁,
    hinter, ?_, ?_, hH, hHcore, hH₀, hH₁⟩
  · apply Subset.antisymm
    · rintro x ⟨hx | hx, hxK⟩
      · exact hx
      · exact hJW₀ (htrace ⟨⟨hxK, hW₁K hx⟩, hW₁U hx⟩)
    · exact fun _ hx => ⟨Or.inl hx, hW₀K hx⟩
  · apply Subset.antisymm
    · rintro x ⟨hx | hx, hxK⟩
      · exact hJW₁ (htrace ⟨⟨hW₀K hx, hxK⟩, hW₀U hx⟩)
      · exact hx
    · exact fun _ hx => ⟨Or.inr hx, hW₁K hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end
