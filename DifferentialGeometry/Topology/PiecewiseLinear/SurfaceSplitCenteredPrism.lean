/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import DifferentialGeometry.Topology.PiecewiseLinear.PrismDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskPair

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem exists_isPLHomeomorphOn_centered_prism_of_boundary_disk_pair
    {P : Set E} (hP : IsPLBall 2 P)
    (K₀ K₁ : Geometry.SimplicialComplex ℝ F) [Finite K₀.faces] [Finite K₁.faces]
    (hK₀ : IsPLBall 3 K₀.space) (hK₁ : IsPLBall 3 K₁.space) {D : Set F}
    (hD₀ : D ⊆ (boundaryComplex 3 K₀).space)
    (hD₁ : D ⊆ (boundaryComplex 3 K₁).space) (hinter : K₀.space ∩ K₁.space = D)
    {g : E → F} (hg : IsPLHomeomorphOn g P D) :
    ∃ ρ : E × ℝ → F,
      IsPLHomeomorphOn ρ (P ×ˢ Icc (-1 : ℝ) 1) (K₀.space ∪ K₁.space) ∧
      (∀ x ∈ P, ρ (x, 0) = g x) ∧
      ρ '' (P ×ˢ Icc (-1 : ℝ) 0) = K₀.space ∧
      ρ '' (P ×ˢ Icc (0 : ℝ) 1) = K₁.space := by
  let _ : DecidableEq F := Classical.decEq _
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  obtain ⟨L, hLfin, hLspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 2 L.space := hLspace.symm ▸ hP
  have hminus : IsPLBall 3 (P ×ˢ Icc (-1 : ℝ) 0) :=
    isPLBall_three_prod hP (isPLBall_Icc (by norm_num))
  have hplus : IsPLBall 3 (P ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hP (isPLBall_Icc (by norm_num))
  obtain ⟨R₀, hR₀fin, hR₀space⟩ := hminus.isPolyhedron.exists_simplicialComplex
  obtain ⟨R₁, hR₁fin, hR₁space⟩ := hplus.isPolyhedron.exists_simplicialComplex
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  let _ : Finite R₁.faces := hR₁fin.to_subtype
  have hR₀ : IsPLBall 3 R₀.space := hR₀space.symm ▸ hminus
  have hR₁ : IsPLBall 3 R₁.space := hR₁space.symm ▸ hplus
  have hboundary₀ := boundaryComplex_space_prism L hL (by norm_num : (-1 : ℝ) < 0)
    R₀ (hLspace.symm ▸ hR₀space)
  have hboundary₁ := boundaryComplex_space_prism L hL (by norm_num : (0 : ℝ) < 1)
    R₁ (hLspace.symm ▸ hR₁space)
  have hmid₀ : P ×ˢ {(0 : ℝ)} ⊆ (boundaryComplex 3 R₀).space := by
    rw [hboundary₀, hLspace]
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact Or.inl ⟨hx, Or.inr ht⟩
  have hmid₁ : P ×ˢ {(0 : ℝ)} ⊆ (boundaryComplex 3 R₁).space := by
    rw [hboundary₁, hLspace]
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact Or.inl ⟨hx, Or.inl ht⟩
  have hmid : IsPLBall 2 (P ×ˢ {(0 : ℝ)}) :=
    hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  have hgmid : IsPLHomeomorphOn (g ∘ Prod.fst) (P ×ˢ {(0 : ℝ)}) D :=
    hP.isPolyhedron.isPLHomeomorphOn_fst_prod_const 0 |>.trans hg
  obtain ⟨f₀, hf₀, hf₀g⟩ :=
    exists_isPLHomeomorphOn_eqOn_disk_of_boundaryComplex R₀ K₀ hR₀ hK₀
      hmid hmid₀ hgmid hD₀
  obtain ⟨f₁, hf₁, hf₁g⟩ :=
    exists_isPLHomeomorphOn_eqOn_disk_of_boundaryComplex R₁ K₁ hR₁ hK₁
      hmid hmid₁ hgmid hD₁
  rw [hR₀space] at hf₀
  rw [hR₁space] at hf₁
  have hsource :
      (P ×ˢ Icc (-1 : ℝ) 0) ∩ (P ×ˢ Icc (0 : ℝ) 1) = P ×ˢ {(0 : ℝ)} := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hx, -, htle⟩, ⟨-, htge, -⟩⟩
      exact ⟨hx, le_antisymm htle htge⟩
    · rintro ⟨hx, ht⟩
      change t = 0 at ht
      subst t
      exact ⟨⟨hx, by norm_num, by norm_num⟩, ⟨hx, by norm_num, by norm_num⟩⟩
  have hagree : EqOn f₀ f₁
      ((P ×ˢ Icc (-1 : ℝ) 0) ∩ (P ×ˢ Icc (0 : ℝ) 1)) := by
    intro z hz
    have hzmid : z ∈ P ×ˢ {(0 : ℝ)} := hsource.subset hz
    exact (hf₀g hzmid).trans (hf₁g hzmid).symm
  have hsurj : SurjOn f₀
      ((P ×ˢ Icc (-1 : ℝ) 0) ∩ (P ×ˢ Icc (0 : ℝ) 1))
      (K₀.space ∩ K₁.space) := by
    intro y hy
    have hyD : y ∈ D := hinter.subset hy
    obtain ⟨x, hx, hxy⟩ := hg.bijOn.surjOn hyD
    have hxmid : (x, (0 : ℝ)) ∈ P ×ˢ {(0 : ℝ)} := ⟨hx, rfl⟩
    refine ⟨(x, 0), hsource.symm.subset hxmid, ?_⟩
    exact (hf₀g hxmid).trans hxy
  obtain ⟨ρ, hρ, hρminus, hρplus⟩ := exists_isPLHomeomorphOn_union
    hminus.isPolyhedron hplus.isPolyhedron hf₀ hf₁ hagree hsurj
  have hunion :
      (P ×ˢ Icc (-1 : ℝ) 0) ∪ (P ×ˢ Icc (0 : ℝ) 1) =
        P ×ˢ Icc (-1 : ℝ) 1 := by
    ext z
    constructor
    · rintro (⟨hz, hzl, hzr⟩ | ⟨hz, hzl, hzr⟩)
      · exact ⟨hz, hzl, hzr.trans (by norm_num)⟩
      · exact ⟨hz, (by norm_num : (-1 : ℝ) ≤ 0).trans hzl, hzr⟩
    · rintro ⟨hz, hzl, hzr⟩
      by_cases ht : z.2 ≤ 0
      · exact Or.inl ⟨hz, hzl, ht⟩
      · exact Or.inr ⟨hz, (lt_of_not_ge ht).le, hzr⟩
  rw [hunion] at hρ
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · intro x hx
    have hxminus : (x, (0 : ℝ)) ∈ P ×ˢ Icc (-1 : ℝ) 0 := ⟨hx, by norm_num⟩
    have hxmid : (x, (0 : ℝ)) ∈ P ×ˢ {(0 : ℝ)} := ⟨hx, rfl⟩
    exact (hρminus hxminus).trans (hf₀g hxmid)
  · exact hρminus.image_eq.trans hf₀.image_eq
  · exact hρplus.image_eq.trans hf₁.image_eq

private theorem IsPLHomeomorphOn.image_stdSimplexBoundary_of_map_disk
    {S A : Set E} {S' A' : Set F} (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    {q : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A)
    (hAS : A ⊆ S) {q' : (Fin 3 → ℝ) → F}
    (hq' : IsPLHomeomorphOn q' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A') (hA'S' : A' ⊆ S')
    {f : E → F} (hf : IsPLHomeomorphOn f S S') (hfA : f '' A = A') :
    f '' (q '' stdSimplexBoundary 2) = q' '' stdSimplexBoundary 2 := by
  have hcl : closure (S \ A) ⊆ S := closure_minimal sdiff_subset hS.isPolyhedron.isClosed
  rw [← hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hAS,
    hf.bijOn.injOn.image_inter hAS hcl, hfA,
    hf.image_closure hS.isPolyhedron.isCompact sdiff_subset,
    hf.bijOn.injOn.image_sdiff_subset hAS, hf.image_eq, hfA,
    hS'.inter_closure_sdiff_eq_image_stdSimplexBoundary hq' hA'S']

theorem IsPLHomeomorphOn.image_stdSimplexBoundary_prism_bottom_union_side_of_complex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space)
    {a b : ℝ} (hab : a < b) {q : (Fin 3 → ℝ) → E × ℝ}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      (K.space ×ˢ {a} ∪ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)) :
    q '' stdSimplexBoundary 2 = (r '' stdSimplexBoundary 2) ×ˢ {b} := by
  classical
  let J := r '' stdSimplexBoundary 2
  let S := K.space ×ˢ {a, b} ∪ J ×ˢ Icc a b
  let A := K.space ×ˢ {a} ∪ J ×ˢ Icc a b
  have hprod : IsPLBall 3 (K.space ×ˢ Icc a b) :=
    isPLBall_three_prod hK (isPLBall_Icc hab)
  obtain ⟨T, hTfin, hTspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT : IsPLBall 3 T.space := hTspace.symm ▸ hprod
  have hboundary := boundaryComplex_space_prism K hK hab T hTspace
  have hJ : J = (boundaryComplex 2 K).space :=
    hr.image_stdSimplexBoundary_eq_boundaryComplex K rfl
  rw [← hJ] at hboundary
  have hS : IsPLSphere 2 S := by
    change IsPLSphere 2 (K.space ×ˢ {a, b} ∪ J ×ˢ Icc a b)
    rw [← hboundary]
    exact isPLSphere_boundaryComplex_space_of_isPLBall T hT
  have hJK : J ⊆ K.space := (image_mono (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hAS : A ⊆ S := union_subset
    (fun _ hx => Or.inl ⟨hx.1, Or.inl hx.2⟩) subset_union_right
  have hdiff : S \ A = (K.space \ J) ×ˢ {b} := by
    ext z
    constructor
    · rintro ⟨⟨hzK, hza | hzb⟩ | hzside, hzA⟩
      · exact (hzA (Or.inl ⟨hzK, hza⟩)).elim
      · refine ⟨⟨hzK, fun hzJ => hzA (Or.inr ⟨hzJ, ?_⟩)⟩, hzb⟩
        rw [show z.2 = b from hzb]
        exact ⟨hab.le, le_rfl⟩
      · exact (hzA (Or.inr hzside)).elim
    · rintro ⟨⟨hzK, hzJ⟩, hzb⟩
      refine ⟨Or.inl ⟨hzK, Or.inr hzb⟩, ?_⟩
      rintro (⟨_, hza⟩ | ⟨hzJ', _⟩)
      · exact hab.ne (hza.symm.trans hzb)
      · exact hzJ hzJ'
  have hcl : closure (S \ A) = K.space ×ˢ {b} := by
    rw [hdiff, closure_prod_eq, hr.closure_sdiff_image_stdSimplexBoundary,
      isClosed_singleton.closure_eq]
  have hmeet : A ∩ (K.space ×ˢ {b}) = J ×ˢ {b} := by
    ext z
    constructor
    · rintro ⟨hzbase | hzside, hz⟩
      · exact (hab.ne (hzbase.2.symm.trans hz.2)).elim
      · exact ⟨hzside.1, hz.2⟩
    · rintro ⟨hzJ, hzb⟩
      refine ⟨Or.inr ⟨hzJ, ?_⟩, hJK hzJ, hzb⟩
      rw [show z.2 = b from hzb]
      exact ⟨hab.le, le_rfl⟩
  have h := hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hAS
  rw [hcl, hmeet] at h
  exact h.symm

open Classical in
private theorem exists_isPLHomeomorphOn_centered_prism_map_boundary_circles_of_centered_prism
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hP : IsPLBall 2 P)
    (K₀ K₁ : Geometry.SimplicialComplex ℝ F) [Finite K₀.faces] [Finite K₁.faces]
    (hK₀ : IsPLBall 3 K₀.space) (hK₁ : IsPLBall 3 K₁.space) {D Q₀ Q₁ : Set F}
    (hD₀ : D ⊆ (boundaryComplex 3 K₀).space)
    (hD₁ : D ⊆ (boundaryComplex 3 K₁).space) (hinter : K₀.space ∩ K₁.space = D)
    {q₀ q₁ : (Fin 3 → ℝ) → F}
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q₀)
    (hq₁ : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q₁)
    (hQ₀ : Q₀ ⊆ (boundaryComplex 3 K₀).space)
    (hQ₁ : Q₁ ⊆ (boundaryComplex 3 K₁).space)
    (hdis₀ : Disjoint D Q₀) (hdis₁ : Disjoint D Q₁)
    {g : E → F} (hg : IsPLHomeomorphOn g P D) :
    ∃ ρ : E × ℝ → F,
      IsPLHomeomorphOn ρ (P ×ˢ Icc (-1 : ℝ) 1) (K₀.space ∪ K₁.space) ∧
      (∀ x ∈ P, ρ (x, 0) = g x) ∧
      ρ '' (P ×ˢ Icc (-1 : ℝ) 0) = K₀.space ∧
      ρ '' (P ×ˢ Icc (0 : ℝ) 1) = K₁.space ∧
      ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(-1 / 2 : ℝ)}) =
        q₀ '' stdSimplexBoundary 2 ∧
      ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(1 / 2 : ℝ)}) =
        q₁ '' stdSimplexBoundary 2 := by
  let _ : DecidableEq F := Classical.decEq _
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  let J := r '' stdSimplexBoundary 2
  let H₀ : Set (E × ℝ) := P ×ˢ Icc (-1 : ℝ) 0
  let H₁ : Set (E × ℝ) := P ×ˢ Icc (0 : ℝ) 1
  let M : Set (E × ℝ) := P ×ˢ ({(0 : ℝ)} : Set ℝ)
  have hminus : IsPLBall 3 H₀ :=
    isPLBall_three_prod hP (isPLBall_Icc (by norm_num))
  have hplus : IsPLBall 3 H₁ :=
    isPLBall_three_prod hP (isPLBall_Icc (by norm_num))
  have hM : IsPLBall 2 M :=
    hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  have hMH₀ : M ⊆ H₀ := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := by simpa only [mem_singleton_iff] using ht
    subst t
    exact ⟨hx, by norm_num, by norm_num⟩
  have hMH₁ : M ⊆ H₁ := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := by simpa only [mem_singleton_iff] using ht
    subst t
    exact ⟨hx, by norm_num, by norm_num⟩
  obtain ⟨ρ, hρ, hρg, hρminus, hρplus⟩ :=
    exists_isPLHomeomorphOn_centered_prism_of_boundary_disk_pair hP K₀ K₁ hK₀ hK₁
      hD₀ hD₁ hinter hg
  have hρ₀ : IsPLHomeomorphOn ρ H₀ K₀.space := by
    have h := hρ.restrict hminus.isPolyhedron (by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact ⟨hx, ht.1, ht.2.trans (by norm_num)⟩)
    rwa [hρminus] at h
  have hρ₁ : IsPLHomeomorphOn ρ H₁ K₁.space := by
    have h := hρ.restrict hplus.isPolyhedron (by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact ⟨hx, (by norm_num : (-1 : ℝ) ≤ 0).trans ht.1, ht.2⟩)
    rwa [hρplus] at h
  have hρM₀ : IsPLHomeomorphOn ρ M (ρ '' M) := hρ₀.restrict hM.isPolyhedron hMH₀
  have hρM : ρ '' M = D := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := by simpa only [mem_singleton_iff] using ht
      subst t
      rw [hρg x hx]
      exact hg.bijOn.mapsTo hx
    · intro hyD
      obtain ⟨x, hxP, hxy⟩ := hg.bijOn.surjOn hyD
      exact ⟨(x, 0), ⟨hxP, rfl⟩, (hρg x hxP).trans hxy⟩
  obtain ⟨L, hLfin, hLspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 2 L.space := hLspace.symm ▸ hP
  have hJ : J = (boundaryComplex 2 L).space :=
    hr.image_stdSimplexBoundary_eq_boundaryComplex L hLspace
  obtain ⟨R₀, hR₀fin, hR₀space⟩ := hminus.isPolyhedron.exists_simplicialComplex
  obtain ⟨R₁, hR₁fin, hR₁space⟩ := hplus.isPolyhedron.exists_simplicialComplex
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  let _ : Finite R₁.faces := hR₁fin.to_subtype
  have hR₀ : IsPLBall 3 R₀.space := hR₀space.symm ▸ hminus
  have hR₁ : IsPLBall 3 R₁.space := hR₁space.symm ▸ hplus
  have hboundary₀ := boundaryComplex_space_prism L hL (by norm_num : (-1 : ℝ) < 0)
    R₀ (hLspace.symm ▸ hR₀space)
  have hboundary₁ := boundaryComplex_space_prism L hL (by norm_num : (0 : ℝ) < 1)
    R₁ (hLspace.symm ▸ hR₁space)
  rw [hLspace, ← hJ] at hboundary₀ hboundary₁
  have hρR₀ : IsPLHomeomorphOn ρ R₀.space K₀.space := by
    rw [hR₀space]
    exact hρ₀
  have hρR₁ : IsPLHomeomorphOn ρ R₁.space K₁.space := by
    rw [hR₁space]
    exact hρ₁
  have hbd₀ : (boundaryComplex 3 K₀).space = ρ '' (boundaryComplex 3 R₀).space :=
    boundaryComplex_space_of_isPLHomeomorphOn R₀ K₀
      hR₀.isCombinatorialManifoldWithBoundary hρR₀
  have hbd₁ : (boundaryComplex 3 K₁).space = ρ '' (boundaryComplex 3 R₁).space :=
    boundaryComplex_space_of_isPLHomeomorphOn R₁ K₁
      hR₁.isCombinatorialManifoldWithBoundary hρR₁
  have hJsub : J ⊆ P := (image_mono (fun _ hx => hx.1)).trans hr.image_eq.subset
  let A₀ : Set (E × ℝ) :=
    P ×ˢ ({(-1 : ℝ)} : Set ℝ) ∪ J ×ˢ Icc (-1 : ℝ) (-1 / 2 : ℝ)
  let B₁ : Set (E × ℝ) :=
    P ×ˢ ({(0 : ℝ)} : Set ℝ) ∪ J ×ˢ Icc (0 : ℝ) (1 / 2 : ℝ)
  let S₀ : Set (E × ℝ) := (boundaryComplex 3 R₀).space
  let S₁ : Set (E × ℝ) := (boundaryComplex 3 R₁).space
  have hA₀ : IsPLBall 2 A₀ := by
    simpa only [A₀, hLspace, ← hJ] using
      isPLBall_prism_bottom_union_side L hL (by norm_num : (-1 : ℝ) < -1 / 2)
  obtain ⟨p₀, hp₀⟩ := id hA₀
  have hp₀boundary : p₀ '' stdSimplexBoundary 2 = J ×ˢ {(-1 / 2 : ℝ)} := by
    have hp₀' : IsPLHomeomorphOn p₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (L.space ×ˢ {(-1 : ℝ)} ∪ (r '' stdSimplexBoundary 2) ×ˢ
          Icc (-1 : ℝ) (-1 / 2 : ℝ)) := by
      simpa only [A₀, J, hLspace] using hp₀
    simpa only [J] using
      (hLspace.symm ▸ hr).image_stdSimplexBoundary_prism_bottom_union_side_of_complex
        L hL (by norm_num : (-1 : ℝ) < -1 / 2) hp₀'
  have hA₀S : A₀ ⊆ S₀ := by
    change A₀ ⊆ (boundaryComplex 3 R₀).space
    rw [hboundary₀]
    rintro z (hz | hz)
    · exact Or.inl ⟨hz.1, Or.inl hz.2⟩
    · exact Or.inr ⟨hz.1, hz.2.1, hz.2.2.trans (by norm_num)⟩
  have hA₀H₀ : A₀ ⊆ H₀ := by
    rintro z (hz | hz)
    · have hz2 : z.2 = -1 := by simpa only [mem_singleton_iff] using hz.2
      exact ⟨hz.1, by linarith, by linarith⟩
    · exact ⟨hJsub hz.1, hz.2.1, hz.2.2.trans (by norm_num)⟩
  have hρA₀ : IsPLHomeomorphOn ρ A₀ (ρ '' A₀) := hρ₀.restrict hA₀.isPolyhedron hA₀H₀
  have hA₀' : IsPLBall 2 (ρ '' A₀) := hA₀.of_isPLHomeomorphOn hρA₀
  have hA₀'B : ρ '' A₀ ⊆ (boundaryComplex 3 K₀).space := by
    rw [hbd₀]
    exact image_mono hA₀S
  have hA₀M : Disjoint A₀ M := by
    rw [disjoint_left]
    rintro ⟨x, t⟩ hzA hzM
    have ht0 : t = 0 := by simpa only [mem_singleton_iff] using hzM.2
    rcases hzA with ⟨-, ht⟩ | ⟨-, ht⟩
    · have htneg : t = -1 := by simpa only [mem_singleton_iff] using ht
      linarith
    · linarith [ht.2]
  have hdisA₀ : Disjoint D (ρ '' A₀) := by
    rw [disjoint_left]
    rintro y hyD hyA
    rw [← hρM] at hyD
    obtain ⟨x, hxM, rfl⟩ := hyD
    obtain ⟨z, hzA, hzx⟩ := hyA
    have hzx' : ρ z = ρ x := hzx
    have hxz : z = x := hρ₀.bijOn.injOn (hA₀H₀ hzA) (hMH₀ hxM) hzx'
    have hxM' : z ∈ M := by simpa only [hxz] using hxM
    exact disjoint_left.mp hA₀M hzA hxM'
  have hB₁ : IsPLBall 2 B₁ := by
    simpa only [B₁, hLspace, ← hJ] using
      isPLBall_prism_bottom_union_side L hL (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨b₁, hb₁⟩ := id hB₁
  have hb₁boundary : b₁ '' stdSimplexBoundary 2 = J ×ˢ {(1 / 2 : ℝ)} := by
    have hb₁' : IsPLHomeomorphOn b₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (L.space ×ˢ ({(0 : ℝ)} : Set ℝ) ∪ (r '' stdSimplexBoundary 2) ×ˢ
          Icc (0 : ℝ) (1 / 2 : ℝ)) := by
      simpa only [B₁, J, hLspace] using hb₁
    simpa only [J] using
      (hLspace.symm ▸ hr).image_stdSimplexBoundary_prism_bottom_union_side_of_complex
        L hL (by norm_num : (0 : ℝ) < 1 / 2) hb₁'
  have hB₁S : B₁ ⊆ S₁ := by
    change B₁ ⊆ (boundaryComplex 3 R₁).space
    rw [hboundary₁]
    rintro z (hz | hz)
    · exact Or.inl ⟨hz.1, Or.inl hz.2⟩
    · exact Or.inr ⟨hz.1, hz.2.1, hz.2.2.trans (by norm_num)⟩
  let A₁ : Set (E × ℝ) := closure (S₁ \ B₁)
  have hS₁ : IsPLSphere 2 S₁ := isPLSphere_boundaryComplex_space_of_isPLBall R₁ hR₁
  have hA₁ : IsPLBall 2 A₁ := hS₁.isPLBall_closure_sdiff hB₁ hB₁S
  obtain ⟨p₁, hp₁⟩ := id hA₁
  have hp₁boundary : p₁ '' stdSimplexBoundary 2 = J ×ˢ {(1 / 2 : ℝ)} := by
    calc
      p₁ '' stdSimplexBoundary 2 = A₁ ∩ B₁ :=
        hS₁.image_stdSimplexBoundary_complement hB₁ hB₁S hp₁
      _ = B₁ ∩ A₁ := inter_comm A₁ B₁
      _ = b₁ '' stdSimplexBoundary 2 :=
        hS₁.inter_closure_sdiff_eq_image_stdSimplexBoundary hb₁ hB₁S
      _ = J ×ˢ {(1 / 2 : ℝ)} := hb₁boundary
  have hA₁S : A₁ ⊆ S₁ := closure_minimal sdiff_subset hS₁.isPolyhedron.isClosed
  have hA₁H₁ : A₁ ⊆ H₁ := by
    rw [← hR₁space]
    exact hA₁S.trans (boundaryComplex_space_subset 3 R₁)
  have hS₁diff : S₁ \ B₁ ⊆ {z : E × ℝ | 1 / 2 ≤ z.2} := by
    rintro z ⟨hzS, hzB⟩
    change z ∈ (boundaryComplex 3 R₁).space at hzS
    rw [hboundary₁] at hzS
    rcases hzS with ⟨hzP, ht | ht⟩ | ⟨hzJ, ht⟩
    · exact (hzB (Or.inl ⟨hzP, ht⟩)).elim
    · change 1 / 2 ≤ z.2
      rw [show z.2 = 1 from ht]
      norm_num
    · exact le_of_not_gt fun hlt => hzB (Or.inr ⟨hzJ, ht.1, hlt.le⟩)
  have hA₁height : A₁ ⊆ {z : E × ℝ | 1 / 2 ≤ z.2} :=
    closure_minimal hS₁diff (isClosed_Ici.preimage continuous_snd)
  have hA₁M : Disjoint A₁ M := by
    rw [disjoint_left]
    rintro ⟨x, t⟩ hzA hzM
    have ht0 : t = 0 := by simpa only [mem_singleton_iff] using hzM.2
    have hth := hA₁height hzA
    change 1 / 2 ≤ t at hth
    linarith
  have hρA₁ : IsPLHomeomorphOn ρ A₁ (ρ '' A₁) := hρ₁.restrict hA₁.isPolyhedron hA₁H₁
  have hA₁' : IsPLBall 2 (ρ '' A₁) := hA₁.of_isPLHomeomorphOn hρA₁
  have hA₁'B : ρ '' A₁ ⊆ (boundaryComplex 3 K₁).space := by
    rw [hbd₁]
    exact image_mono hA₁S
  have hdisA₁ : Disjoint D (ρ '' A₁) := by
    rw [disjoint_left]
    rintro y hyD hyA
    rw [← hρM] at hyD
    obtain ⟨x, hxM, rfl⟩ := hyD
    obtain ⟨z, hzA, hzx⟩ := hyA
    have hzx' : ρ z = ρ x := hzx
    have hxz : z = x := hρ₁.bijOn.injOn (hA₁H₁ hzA) (hMH₁ hxM) hzx'
    have hxM' : z ∈ M := by simpa only [hxz] using hxM
    exact disjoint_left.mp hA₁M hzA hxM'
  have hD : IsPLBall 2 D := hP.of_isPLHomeomorphOn hg
  have hQ₀ball : IsPLBall 2 Q₀ := ⟨q₀, hq₀⟩
  have hQ₁ball : IsPLBall 2 Q₁ := ⟨q₁, hq₁⟩
  obtain ⟨h₀, hh₀, hh₀D, hh₀A⟩ :=
    exists_isPLHomeomorphOn_map_disk_pair_of_boundaryComplex K₀ K₀ hK₀ hK₀
      hD hD₀ hA₀' hA₀'B hdisA₀ hQ₀ball hQ₀ hdis₀
      (g := (id : F → F)) hD.isPolyhedron.isPLHomeomorphOn_id hD₀
  obtain ⟨h₁, hh₁, hh₁D, hh₁A⟩ :=
    exists_isPLHomeomorphOn_map_disk_pair_of_boundaryComplex K₁ K₁ hK₁ hK₁
      hD hD₁ hA₁' hA₁'B hdisA₁ hQ₁ball hQ₁ hdis₁
      (g := (id : F → F)) hD.isPolyhedron.isPLHomeomorphOn_id hD₁
  have hf₀ : IsPLHomeomorphOn (h₀ ∘ ρ) H₀ K₀.space := hρ₀.trans hh₀
  have hf₁ : IsPLHomeomorphOn (h₁ ∘ ρ) H₁ K₁.space := hρ₁.trans hh₁
  have hagree : EqOn (h₀ ∘ ρ) (h₁ ∘ ρ) (H₀ ∩ H₁) := by
    rintro ⟨x, t⟩ hz
    have ht0 : t = 0 := le_antisymm hz.1.2.2 hz.2.2.1
    subst t
    have hxP : x ∈ P := hz.1.1
    change h₀ (ρ (x, 0)) = h₁ (ρ (x, 0))
    rw [hρg x hxP]
    exact (hh₀D (hg.bijOn.mapsTo hxP)).trans (hh₁D (hg.bijOn.mapsTo hxP)).symm
  have hsurj : SurjOn (h₀ ∘ ρ) (H₀ ∩ H₁) (K₀.space ∩ K₁.space) := by
    intro y hy
    have hyD : y ∈ D := hinter.subset hy
    obtain ⟨x, hxP, hxy⟩ := hg.bijOn.surjOn hyD
    refine ⟨(x, 0), ⟨⟨hxP, by norm_num, by norm_num⟩,
      ⟨hxP, by norm_num, by norm_num⟩⟩, ?_⟩
    change h₀ (ρ (x, 0)) = y
    rw [hρg x hxP]
    exact (hh₀D (hxy ▸ hyD)).trans hxy
  obtain ⟨ρ', hρ', hρ'₀, hρ'₁⟩ :=
    exists_isPLHomeomorphOn_union hminus.isPolyhedron hplus.isPolyhedron hf₀ hf₁ hagree hsurj
  have hunion : H₀ ∪ H₁ = P ×ˢ Icc (-1 : ℝ) 1 := by
    ext ⟨x, t⟩
    constructor
    · rintro (⟨hx, htl, htr⟩ | ⟨hx, htl, htr⟩)
      · exact ⟨hx, htl, htr.trans (by norm_num)⟩
      · exact ⟨hx, (by norm_num : (-1 : ℝ) ≤ 0).trans htl, htr⟩
    · rintro ⟨hx, htl, htr⟩
      by_cases ht : t ≤ 0
      · exact Or.inl ⟨hx, htl, ht⟩
      · exact Or.inr ⟨hx, (lt_of_not_ge ht).le, htr⟩
  rw [hunion] at hρ'
  have hcircle₀src : IsPLHomeomorphOn (ρ ∘ p₀)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (ρ '' A₀) := hp₀.trans hρA₀
  let _ : Finite (boundaryComplex 3 K₀).faces :=
    (boundaryComplex_faces_finite 3 K₀).to_subtype
  have hh₀bd : IsPLHomeomorphOn h₀ (boundaryComplex 3 K₀).space
      (boundaryComplex 3 K₀).space := by
    have h := hh₀.restrict (isPolyhedron_space (boundaryComplex 3 K₀))
      (boundaryComplex_space_subset 3 K₀)
    rw [← boundaryComplex_space_of_isPLHomeomorphOn K₀ K₀
      hK₀.isCombinatorialManifoldWithBoundary hh₀] at h
    exact h
  have hcircle₀helper := IsPLHomeomorphOn.image_stdSimplexBoundary_of_map_disk
    (isPLSphere_boundaryComplex_space_of_isPLBall K₀ hK₀)
    (isPLSphere_boundaryComplex_space_of_isPLBall K₀ hK₀)
    hcircle₀src hA₀'B hq₀ hQ₀ hh₀bd hh₀A
  have hcircle₀ : h₀ '' (ρ '' (J ×ˢ {(-1 / 2 : ℝ)})) =
      q₀ '' stdSimplexBoundary 2 := by
    simpa only [image_comp, hp₀boundary] using hcircle₀helper
  have hJ₀sub : J ×ˢ ({(-1 / 2 : ℝ)} : Set ℝ) ⊆ H₀ := by
    rintro ⟨x, t⟩ ⟨hxJ, ht⟩
    have ht2 : t = -1 / 2 := by simpa only [mem_singleton_iff] using ht
    exact ⟨hJsub hxJ, by rw [ht2]; norm_num, by rw [ht2]; norm_num⟩
  have hcircle₁src : IsPLHomeomorphOn (ρ ∘ p₁)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (ρ '' A₁) := hp₁.trans hρA₁
  let _ : Finite (boundaryComplex 3 K₁).faces :=
    (boundaryComplex_faces_finite 3 K₁).to_subtype
  have hh₁bd : IsPLHomeomorphOn h₁ (boundaryComplex 3 K₁).space
      (boundaryComplex 3 K₁).space := by
    have h := hh₁.restrict (isPolyhedron_space (boundaryComplex 3 K₁))
      (boundaryComplex_space_subset 3 K₁)
    rw [← boundaryComplex_space_of_isPLHomeomorphOn K₁ K₁
      hK₁.isCombinatorialManifoldWithBoundary hh₁] at h
    exact h
  have hcircle₁helper := IsPLHomeomorphOn.image_stdSimplexBoundary_of_map_disk
    (isPLSphere_boundaryComplex_space_of_isPLBall K₁ hK₁)
    (isPLSphere_boundaryComplex_space_of_isPLBall K₁ hK₁)
    hcircle₁src hA₁'B hq₁ hQ₁ hh₁bd hh₁A
  have hcircle₁ : h₁ '' (ρ '' (J ×ˢ {(1 / 2 : ℝ)})) =
      q₁ '' stdSimplexBoundary 2 := by
    simpa only [image_comp, hp₁boundary] using hcircle₁helper
  have hJ₁sub : J ×ˢ ({(1 / 2 : ℝ)} : Set ℝ) ⊆ H₁ := by
    rintro ⟨x, t⟩ ⟨hxJ, ht⟩
    have ht2 : t = 1 / 2 := by simpa only [mem_singleton_iff] using ht
    exact ⟨hJsub hxJ, by rw [ht2]; norm_num, by rw [ht2]; norm_num⟩
  refine ⟨ρ', hρ', ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx₀ : (x, 0) ∈ H₀ := ⟨hx, by norm_num, by norm_num⟩
    exact (hρ'₀ hx₀).trans ((by
      change h₀ (ρ (x, 0)) = g x
      rw [hρg x hx]
      exact hh₀D (hg.bijOn.mapsTo hx)))
  · exact hρ'₀.image_eq.trans hf₀.image_eq
  · exact hρ'₁.image_eq.trans hf₁.image_eq
  · calc
      ρ' '' (J ×ˢ {(-1 / 2 : ℝ)}) = (h₀ ∘ ρ) '' (J ×ˢ {(-1 / 2 : ℝ)}) :=
        (hρ'₀.mono hJ₀sub).image_eq
      _ = h₀ '' (ρ '' (J ×ˢ {(-1 / 2 : ℝ)})) := by rw [image_comp]
      _ = q₀ '' stdSimplexBoundary 2 := hcircle₀
  · calc
      ρ' '' (J ×ˢ {(1 / 2 : ℝ)}) = (h₁ ∘ ρ) '' (J ×ˢ {(1 / 2 : ℝ)}) :=
        (hρ'₁.mono hJ₁sub).image_eq
      _ = h₁ '' (ρ '' (J ×ˢ {(1 / 2 : ℝ)})) := by rw [image_comp]
      _ = q₁ '' stdSimplexBoundary 2 := hcircle₁

open Classical in
theorem exists_isPLHomeomorphOn_centered_prism_map_boundary_circles
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (K₀ K₁ : Geometry.SimplicialComplex ℝ F) [Finite K₀.faces] [Finite K₁.faces]
    (hK₀ : IsPLBall 3 K₀.space) (hK₁ : IsPLBall 3 K₁.space) {D Q₀ Q₁ : Set F}
    (hD₀ : D ⊆ (boundaryComplex 3 K₀).space)
    (hD₁ : D ⊆ (boundaryComplex 3 K₁).space) (hinter : K₀.space ∩ K₁.space = D)
    {q₀ q₁ : (Fin 3 → ℝ) → F}
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q₀)
    (hq₁ : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q₁)
    (hQ₀ : Q₀ ⊆ (boundaryComplex 3 K₀).space)
    (hQ₁ : Q₁ ⊆ (boundaryComplex 3 K₁).space)
    (hdis₀ : Disjoint D Q₀) (hdis₁ : Disjoint D Q₁)
    {g : E → F} (hg : IsPLHomeomorphOn g P D) :
    ∃ ρ : E × ℝ → F,
      IsPLHomeomorphOn ρ (P ×ˢ Icc (-1 : ℝ) 1) (K₀.space ∪ K₁.space) ∧
      (∀ x ∈ P, ρ (x, 0) = g x) ∧
      ρ '' (P ×ˢ Icc (-1 : ℝ) 0) = K₀.space ∧
      ρ '' (P ×ˢ Icc (0 : ℝ) 1) = K₁.space ∧
      ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(-1 / 2 : ℝ)}) =
        q₀ '' stdSimplexBoundary 2 ∧
      ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(1 / 2 : ℝ)}) =
        q₁ '' stdSimplexBoundary 2 := by
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  exact exists_isPLHomeomorphOn_centered_prism_map_boundary_circles_of_centered_prism
    hr hP K₀ K₁ hK₀ hK₁ hD₀ hD₁ hinter hq₀ hq₁ hQ₀ hQ₁ hdis₀ hdis₁ hg

end DifferentialGeometry.Topology.PiecewiseLinear
