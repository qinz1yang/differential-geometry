/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.LinkSection
public import DifferentialGeometry.Topology.PiecewiseLinear.Prism

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem exists_map_of_interval_parameters {A : Set E} {B : Set F}
    {γ : ℝ → E} {δ : ℝ → F} (hγ : IsPLHomeomorphOn γ (Icc 0 1) A)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) B) :
    ∃ f : E → F, IsPLHomeomorphOn f A B ∧ f (γ 0) = δ 0 ∧ f (γ 1) = δ 1 := by
  refine ⟨δ ∘ Function.invFunOn γ (Icc 0 1), hγ.symm.trans hδ, ?_, ?_⟩
  · change δ (Function.invFunOn γ (Icc 0 1) (γ 0)) = δ 0
    rw [hγ.bijOn.invOn_invFunOn.1 (by norm_num)]
  · change δ (Function.invFunOn γ (Icc 0 1) (γ 1)) = δ 1
    rw [hγ.bijOn.invOn_invFunOn.1 (by norm_num)]

theorem exists_isPLHomeomorphOn_pair_of_isPLSphere_one
    {S : Set E} {S' : Set F} (hS : IsPLSphere 1 S) (hS' : IsPLSphere 1 S')
    {p q : E} {p' q' : F} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hp' : p' ∈ S') (hq' : q' ∈ S') (hpq' : p' ≠ q') :
    ∃ f : E → F, IsPLHomeomorphOn f S S' ∧ f p = p' ∧ f q = q' := by
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hunion, hinter⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS hp hq hpq
  obtain ⟨A', B', γ', δ', hγ', hδ', hγ'0, hγ'1, hδ'0, hδ'1, hunion', hinter'⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS' hp' hq' hpq'
  obtain ⟨f, hf, hf0, hf1⟩ := exists_map_of_interval_parameters hγ hγ'
  obtain ⟨g, hg, hg0, hg1⟩ := exists_map_of_interval_parameters hδ hδ'
  rw [hγ0, hγ'0] at hf0
  rw [hγ1, hγ'1] at hf1
  rw [hδ0, hδ'0] at hg0
  rw [hδ1, hδ'1] at hg1
  have hfg : EqOn f g (A ∩ B) := by
    rw [hinter]
    rintro x (rfl | rfl)
    · exact hf0.trans hg0.symm
    · exact hf1.trans hg1.symm
  have hsurj : SurjOn f (A ∩ B) (A' ∩ B') := by
    rw [hinter, hinter']
    rintro x (rfl | rfl)
    · exact ⟨p, by simp, hf0⟩
    · exact ⟨q, by simp, hf1⟩
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc (by norm_num)
  obtain ⟨H, hH, hHf, -⟩ := exists_isPLHomeomorphOn_union
    (hI.of_isPLHomeomorphOn hγ).isPolyhedron (hI.of_isPLHomeomorphOn hδ).isPolyhedron
    hf hg hfg hsurj
  rw [hunion, hunion'] at hH
  have hpA : p ∈ A := hγ0 ▸ hγ.bijOn.mapsTo (by norm_num)
  have hqA : q ∈ A := hγ1 ▸ hγ.bijOn.mapsTo (by norm_num)
  exact ⟨H, hH, (hHf hpA).trans hf0, (hHf hqA).trans hf1⟩

theorem exists_isPLHomeomorphOn_map_crosscut_eqOn_boundary
    {D J P : Set E} {D' J' P' : Set F}
    {u : (Fin 3 → ℝ) → E} (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (huJ : u '' stdSimplexBoundary 2 = J)
    {u' : (Fin 3 → ℝ) → F} (hu' : IsPLHomeomorphOn u' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D')
    (huJ' : u' '' stdSimplexBoundary 2 = J')
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) P)
    (hPD : P ⊆ D) (hinter : P ∩ J = {γ 0, γ 1})
    {γ' : ℝ → F} (hγ' : IsPLHomeomorphOn γ' (Icc 0 1) P')
    (hPD' : P' ⊆ D') (hinter' : P' ∩ J' = {γ' 0, γ' 1})
    {f : E → F} (hf : IsPLHomeomorphOn f J J')
    (hf0 : f (γ 0) = γ' 0) (hf1 : f (γ 1) = γ' 1) :
    ∃ G : E → F, IsPLHomeomorphOn G D D' ∧ EqOn G f J ∧ G '' P = P' := by
  obtain ⟨g, hg, hg0, hg1⟩ := exists_map_of_interval_parameters hγ hγ'
  have hJ : IsPLSphere 1 J := huJ ▸ hu.isPLSphere_image_stdSimplexBoundary
  have hP : IsPLBall 1 P := (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hγ
  have hfg : EqOn f g (J ∩ P) := by
    rw [inter_comm, hinter]
    rintro x (rfl | rfl)
    · exact hf0.trans hg0.symm
    · exact hf1.trans hg1.symm
  have hsurj : SurjOn f (J ∩ P) (J' ∩ P') := by
    rw [inter_comm J P, hinter, inter_comm J' P', hinter']
    rintro x (rfl | rfl)
    · exact ⟨γ 0, by simp, hf0⟩
    · exact ⟨γ 1, by simp, hf1⟩
  obtain ⟨h, hh, hhf, hhg⟩ := exists_isPLHomeomorphOn_union
    hJ.isPolyhedron hP.isPolyhedron hf hg hfg hsurj
  obtain ⟨G, hG, hGh⟩ := exists_isPLHomeomorphOn_eqOn_disk_crosscut hu huJ hu' huJ'
    hγ hPD hinter hPD' hh (hhf.image_eq.trans hf.image_eq) (hhg.image_eq.trans hg.image_eq)
  refine ⟨G, hG, fun x hx => (hGh (Or.inl hx)).trans (hhf hx), ?_⟩
  exact (show EqOn G g P from fun x hx => (hGh (Or.inr hx)).trans (hhg hx)).image_eq.trans
      hg.image_eq

theorem exists_isPLHomeomorphOn_disk_pair_eqOn_boundary
    {A B J P Q : Set E} {A' B' J' P' Q' : Set F}
    {u v : (Fin 3 → ℝ) → E}
    (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A)
    (hv : IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B)
    (huJ : u '' stdSimplexBoundary 2 = J) (hvJ : v '' stdSimplexBoundary 2 = J)
    (hAB : A ∩ B = J)
    {u' v' : (Fin 3 → ℝ) → F}
    (hu' : IsPLHomeomorphOn u' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A')
    (hv' : IsPLHomeomorphOn v' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B')
    (huJ' : u' '' stdSimplexBoundary 2 = J') (hvJ' : v' '' stdSimplexBoundary 2 = J')
    (hAB' : A' ∩ B' = J')
    {γ δ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) P)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) Q)
    (hPA : P ⊆ A) (hQB : Q ⊆ B)
    (hPJ : P ∩ J = {γ 0, γ 1}) (hQJ : Q ∩ J = {δ 0, δ 1})
    {γ' δ' : ℝ → F} (hγ' : IsPLHomeomorphOn γ' (Icc 0 1) P')
    (hδ' : IsPLHomeomorphOn δ' (Icc 0 1) Q')
    (hPA' : P' ⊆ A') (hQB' : Q' ⊆ B')
    (hPJ' : P' ∩ J' = {γ' 0, γ' 1}) (hQJ' : Q' ∩ J' = {δ' 0, δ' 1})
    {f : E → F} (hf : IsPLHomeomorphOn f J J')
    (hfγ0 : f (γ 0) = γ' 0) (hfγ1 : f (γ 1) = γ' 1)
    (hfδ0 : f (δ 0) = δ' 0) (hfδ1 : f (δ 1) = δ' 1) :
    ∃ G : E → F, IsPLHomeomorphOn G (A ∪ B) (A' ∪ B') ∧ EqOn G f J ∧
      G '' A = A' ∧ G '' B = B' ∧ G '' P = P' ∧ G '' Q = Q' := by
  obtain ⟨g, hg, hgf, hgP⟩ := exists_isPLHomeomorphOn_map_crosscut_eqOn_boundary
    hu huJ hu' huJ' hγ hPA hPJ hγ' hPA' hPJ' hf hfγ0 hfγ1
  obtain ⟨h, hh, hhf, hhQ⟩ := exists_isPLHomeomorphOn_map_crosscut_eqOn_boundary
    hv hvJ hv' hvJ' hδ hQB hQJ hδ' hQB' hQJ' hf hfδ0 hfδ1
  have hgh : EqOn g h (A ∩ B) := by
    rw [hAB]
    exact hgf.trans hhf.symm
  have hsurj : SurjOn g (A ∩ B) (A' ∩ B') := by
    rw [hAB, hAB']
    exact (hgf.image_eq.trans hf.image_eq).superset
  obtain ⟨G, hG, hGg, hGh⟩ := exists_isPLHomeomorphOn_union
    (show IsPLBall 2 A from ⟨u, hu⟩).isPolyhedron (show IsPLBall 2 B from ⟨v, hv⟩).isPolyhedron
    hg hh hgh hsurj
  have hJA : J ⊆ A := hAB.symm.subset.trans inter_subset_left
  exact ⟨G, hG, (hGg.mono hJA).trans hgf, hGg.image_eq.trans hg.image_eq,
    hGh.image_eq.trans hh.image_eq, (hGg.mono hPA).image_eq.trans hgP,
    (hGh.mono hQB).image_eq.trans hhQ⟩

theorem exists_isPLHomeomorphOn_disk_pair_map_crosscuts
    {A B J P Q : Set E} {A' B' J' P' Q' : Set F}
    {u v : (Fin 3 → ℝ) → E}
    (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A)
    (hv : IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B)
    (huJ : u '' stdSimplexBoundary 2 = J) (hvJ : v '' stdSimplexBoundary 2 = J)
    (hAB : A ∩ B = J)
    {u' v' : (Fin 3 → ℝ) → F}
    (hu' : IsPLHomeomorphOn u' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A')
    (hv' : IsPLHomeomorphOn v' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B')
    (huJ' : u' '' stdSimplexBoundary 2 = J') (hvJ' : v' '' stdSimplexBoundary 2 = J')
    (hAB' : A' ∩ B' = J')
    {γ δ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) P)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) Q)
    (hPA : P ⊆ A) (hQB : Q ⊆ B)
    (hPJ : P ∩ J = {γ 0, γ 1}) (hQJ : Q ∩ J = {δ 0, δ 1})
    (hδ0 : δ 0 = γ 0) (hδ1 : δ 1 = γ 1)
    {γ' δ' : ℝ → F} (hγ' : IsPLHomeomorphOn γ' (Icc 0 1) P')
    (hδ' : IsPLHomeomorphOn δ' (Icc 0 1) Q')
    (hPA' : P' ⊆ A') (hQB' : Q' ⊆ B')
    (hPJ' : P' ∩ J' = {γ' 0, γ' 1}) (hQJ' : Q' ∩ J' = {δ' 0, δ' 1})
    (hδ'0 : δ' 0 = γ' 0) (hδ'1 : δ' 1 = γ' 1) :
    ∃ G : E → F, IsPLHomeomorphOn G (A ∪ B) (A' ∪ B') ∧
      G '' J = J' ∧ G '' A = A' ∧ G '' B = B' ∧ G '' P = P' ∧ G '' Q = Q' ∧
      G (γ 0) = γ' 0 ∧ G (γ 1) = γ' 1 := by
  have hp : γ 0 ∈ J := (hPJ.symm.subset (by simp)).2
  have hq : γ 1 ∈ J := (hPJ.symm.subset (by simp)).2
  have hp' : γ' 0 ∈ J' := (hPJ'.symm.subset (by simp)).2
  have hq' : γ' 1 ∈ J' := (hPJ'.symm.subset (by simp)).2
  have hpq : γ 0 ≠ γ 1 := fun h => zero_ne_one (hγ.bijOn.injOn (by norm_num) (by norm_num) h)
  have hpq' : γ' 0 ≠ γ' 1 := fun h => zero_ne_one (hγ'.bijOn.injOn (by norm_num) (by norm_num) h)
  obtain ⟨f, hf, hf0, hf1⟩ := exists_isPLHomeomorphOn_pair_of_isPLSphere_one
    (huJ ▸ hu.isPLSphere_image_stdSimplexBoundary) (huJ' ▸ hu'.isPLSphere_image_stdSimplexBoundary)
    hp hq hpq hp' hq' hpq'
  obtain ⟨G, hG, hGf, hGA, hGB, hGP, hGQ⟩ := exists_isPLHomeomorphOn_disk_pair_eqOn_boundary
    hu hv huJ hvJ hAB hu' hv' huJ' hvJ' hAB' hγ hδ hPA hQB hPJ hQJ
    hγ' hδ' hPA' hQB' hPJ' hQJ' hf hf0 hf1 (by rw [hδ0, hδ'0, hf0]) (by rw [hδ1, hδ'1, hf1])
  exact ⟨G, hG, hGf.image_eq.trans hf.image_eq, hGA, hGB, hGP, hGQ,
    (hGf hp).trans hf0, (hGf hq).trans hf1⟩
end DifferentialGeometry.Topology.PiecewiseLinear

section SurfaceBigonSlide

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_crosscut_between_boundary_points
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {a : (Fin 3 → ℝ) → E}
    (ha : IsPLHomeomorphOn a (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A) {x y : E}
    (hx : x ∈ a '' stdSimplexBoundary 2) (hy : y ∈ a '' stdSimplexBoundary 2)
    (hxy : x ≠ y) :
    ∃ (P : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) P ∧ P ⊆ A ∧
      γ 0 = x ∧ γ 1 = y ∧ P ∩ a '' stdSimplexBoundary 2 = {x, y} := by
  classical
  let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS : IsPLBall 2 S := isPLBall_unit_square
  have hfront : frontier S =
      Icc (0 : ℝ) 1 ×ˢ {0, 1} ∪ ({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    simp only [S, frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
  have h₀ : ((0 : ℝ), (0 : ℝ)) ∈ frontier S := by rw [hfront]; simp
  have h₁ : ((1 : ℝ), (1 : ℝ)) ∈ frontier S := by rw [hfront]; simp
  obtain ⟨s, hs⟩ := hS
  have hS : IsPLBall 2 S := ⟨s, hs⟩
  obtain ⟨T, hTfin, hTspace⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hsT : IsPLHomeomorphOn s (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) T.space := hTspace.symm ▸ hs
  have hsbd : s '' stdSimplexBoundary 2 = frontier S := by
    have h := frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) T
      (show IsPLBall 2 T.space from ⟨s, hsT⟩).isCombinatorialManifoldWithBoundary
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex T hsT,
      simplexBoundary_stdVertices_space, hTspace] at h
    exact h.symm
  obtain ⟨b, hb, hb₀, hb₁⟩ := exists_isPLHomeomorphOn_pair_of_isPLSphere_one
    (hsbd ▸ hs.isPLSphere_image_stdSimplexBoundary) ha.isPLSphere_image_stdSimplexBoundary
    h₀ h₁ (by simp) hx hy hxy
  obtain ⟨H, hH, hHb⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hs ha
    (hsbd.symm ▸ hb)
  rw [hsbd] at hHb
  let δ : ℝ → ℝ × ℝ := fun t => (t, t)
  have hδ : IsPLHomeomorphOn δ (Icc 0 1) (δ '' Icc 0 1) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    · exact isPiecewiseAffineOn_of_affine_of_isHPolytope
        ((AffineMap.id ℝ ℝ).prod (AffineMap.id ℝ ℝ)) isHPolytope_Icc
    · exact (show InjOn δ (Icc 0 1) from fun _ _ _ _ h => congrArg Prod.fst h).bijOn_image
  have hδS : δ '' Icc 0 1 ⊆ S := by rintro _ ⟨t, ht, rfl⟩; exact ⟨ht, ht⟩
  have hδbd : (δ '' Icc 0 1) ∩ frontier S = {((0 : ℝ), 0), (1, 1)} := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, htf⟩
      rw [hfront] at htf
      rcases htf with ⟨-, ht⟩ | ⟨ht, -⟩ <;>
        rcases ht with ht | ht <;> change t = _ at ht <;> simp [δ, ht]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by norm_num, rfl⟩, h₀⟩
      · exact ⟨⟨1, by norm_num, rfl⟩, h₁⟩
  have hpoly := (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ
  have hγ := hδ.trans (hH.restrict hpoly.isPolyhedron hδS)
  have hH₀ : H ((0 : ℝ), (0 : ℝ)) = x := (hHb h₀).trans hb₀
  have hH₁ : H ((1 : ℝ), (1 : ℝ)) = y := (hHb h₁).trans hb₁
  refine ⟨H '' (δ '' Icc 0 1), H ∘ δ, hγ, image_subset_iff.mpr
    (hH.bijOn.mapsTo.mono_left hδS), hH₀, hH₁, ?_⟩
  have hHbd : H '' frontier S = a '' stdSimplexBoundary 2 :=
    hHb.image_eq.trans hb.image_eq
  rw [← hHbd, ← hH.bijOn.injOn.image_inter hδS
    ((show IsPLBall 2 S from ⟨s, hs⟩).isPolyhedron.isClosed.frontier_subset),
    hδbd, image_pair, hH₀, hH₁]

theorem IsCombinatorialManifold.exists_crosscut_slide_of_side_disk
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {N A J L : Set E}
    {n a : (Fin 3 → ℝ) → E} (hn : IsPLHomeomorphOn n (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N)
    (hNK : N ⊆ K.space) (hJK : J ⊆ K.space) {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) (J ∩ N))
    (hends : (J ∩ N) ∩ n '' stdSimplexBoundary 2 = {γ 0, γ 1})
    (ha : IsPLHomeomorphOn a (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A) (hAN : A ⊆ N)
    (hside : A ∩ (L ∪ n '' stdSimplexBoundary 2) ⊆ a '' stdSimplexBoundary 2)
    (h₀ : γ 0 ∈ a '' stdSimplexBoundary 2) (h₁ : γ 1 ∈ a '' stdSimplexBoundary 2)
    (h₀L : γ 0 ∉ L) (h₁L : γ 1 ∉ L) :
    ∃ H : E → E, IsPLHomeomorphOn H K.space K.space ∧
      EqOn H id (closure (K.space \ N)) ∧ H '' N = N ∧
      H '' J ∩ L = (J \ N) ∩ L := by
  have hne : γ 0 ≠ γ 1 :=
    fun h => zero_ne_one (hγ.bijOn.injOn (by norm_num) (by norm_num) h)
  obtain ⟨P, δ, hδ, hPA, hδ₀, hδ₁, hPbd⟩ :=
    ha.exists_crosscut_between_boundary_points h₀ h₁ hne
  have hPN : P ⊆ N := hPA.trans hAN
  have h₀bd : γ 0 ∈ n '' stdSimplexBoundary 2 :=
    (hends.symm.subset (by simp)).2
  have h₁bd : γ 1 ∈ n '' stdSimplexBoundary 2 :=
    (hends.symm.subset (by simp)).2
  have hPends : P ∩ n '' stdSimplexBoundary 2 = {δ 0, δ 1} := by
    rw [hδ₀, hδ₁]
    apply Subset.antisymm
    · intro x hx
      exact hPbd.subset ⟨hx.1, hside ⟨hPA hx.1, Or.inr hx.2⟩⟩
    · rintro x (rfl | rfl)
      · exact ⟨(hPbd.symm.subset (by simp)).1, h₀bd⟩
      · exact ⟨(hPbd.symm.subset (by simp)).1, h₁bd⟩
  have hPL : Disjoint P L := by
    apply disjoint_left.mpr
    intro x hxP hxL
    rcases hPbd.subset ⟨hxP, hside ⟨hPA hxP, Or.inl hxL⟩⟩ with hx | hx
    · exact h₀L (hx ▸ hxL)
    · exact h₁L (hx ▸ hxL)
  have hN : IsPLBall 2 N := ⟨n, hn⟩
  obtain ⟨g, hg, hgfix, hgP⟩ := exists_isPLHomeomorphOn_map_crosscut_eqOn_boundary
    hn rfl hn rfl hγ inter_subset_right hends hδ hPN hPends
    hn.isPLSphere_image_stdSimplexBoundary.isPolyhedron.isPLHomeomorphOn_id
    hδ₀.symm hδ₁.symm
  let C := closure (K.space \ N)
  have hC : IsPolyhedron C := (isPolyhedron_space K).closure_sdiff hN.isPolyhedron
  have hCK : C ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hNC : N ∩ C = n '' stdSimplexBoundary 2 :=
    hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hn hNK
  have hcover : N ∪ C = K.space := by
    apply Subset.antisymm (union_subset hNK hCK)
    intro x hx
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    · exact Or.inr (subset_closure ⟨hx, hxN⟩)
  obtain ⟨H, hH, hHg, hHC⟩ := exists_isPLHomeomorphOn_union hN.isPolyhedron hC hg
    hC.isPLHomeomorphOn_id (fun _ hx => hgfix (hNC.subset hx))
    (fun x hx => ⟨x, hx, hgfix (hNC.subset hx)⟩)
  rw [hcover] at hH
  have hHN : H '' N = N := hHg.image_eq.trans hg.image_eq
  have hHP : H '' (J ∩ N) = P :=
    (hHg.mono inter_subset_right).image_eq.trans hgP
  refine ⟨H, hH, hHC, hHN, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hyL⟩
    by_cases hyN : y ∈ N
    · exact (disjoint_left.mp hPL (hHP.subset ⟨y, ⟨hy, hyN⟩, rfl⟩) hyL).elim
    · have hfix := hHC (subset_closure ⟨hJK hy, hyN⟩)
      rw [hfix] at hyL ⊢
      exact ⟨⟨hy, hyN⟩, hyL⟩
  · rintro ⟨⟨hxJ, hxN⟩, hxL⟩
    exact ⟨⟨x, hxJ, hHC (subset_closure ⟨hJK hxJ, hxN⟩)⟩, hxL⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceBigonSlide

section LinkPair

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem union_halfSpace_inter {X : Type*} (S : Set X) (ℓ : X → ℝ) :
    (S ∩ {x | 0 ≤ ℓ x}) ∪ (S ∩ {x | ℓ x ≤ 0}) = S := by
  ext x
  constructor
  · exact fun h => h.elim And.left And.left
  · intro hx
    exact (le_total 0 (ℓ x)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)

private theorem inter_halfSpace_inter {X : Type*} (S : Set X) (ℓ : X → ℝ) :
    (S ∩ {x | 0 ≤ ℓ x}) ∩ (S ∩ {x | ℓ x ≤ 0}) = S ∩ {x | ℓ x = 0} := by
  ext x
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.ge⟩, ⟨h.1, h.2.le⟩⟩⟩

private theorem halfSpace_inter_fiber {X : Type*} {S J : Set X} (hJS : J ⊆ S) (ℓ : X → ℝ) :
    (J ∩ {x | 0 ≤ ℓ x}) ∩ (S ∩ {x | ℓ x = 0}) = J ∩ {x | ℓ x = 0} ∧
      (J ∩ {x | ℓ x ≤ 0}) ∩ (S ∩ {x | ℓ x = 0}) = J ∩ {x | ℓ x = 0} := by
  constructor
  · ext x
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, ⟨hJS h.1, h.2⟩⟩⟩
  · ext x
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, ⟨hJS h.1, h.2⟩⟩⟩

private theorem exists_geometricLink_disk_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (hn : Module.finrank ℝ E = 3) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (hK : K.space ∈ 𝓝 p)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hpℓ : ℓ p = 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ 0} ∨
      convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ ℓ x}) :
    ∃ u v : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        ((SimplicialComplex.geometricLink K {p}).space ∩ {x | 0 ≤ ℓ x}) ∧
      IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x ≤ 0}) ∧
      u '' stdSimplexBoundary 2 = (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = 0} ∧
      v '' stdSimplexBoundary 2 = (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = 0} :=
          by
  obtain ⟨u, hu, huB⟩ := exists_isPLHomeomorphOn_geometricLink_halfSpace hn K hp hK ℓ hℓ hpℓ hside
  obtain ⟨v, hv, hvB⟩ := exists_isPLHomeomorphOn_geometricLink_halfSpace hn K hp hK (-ℓ)
    (neg_ne_zero.mpr hℓ) (by simp [hpℓ]) (by
      intro s hs
      simpa only [neg_apply, neg_nonpos, neg_nonneg] using (hside s hs).symm)
  simp only [neg_apply, neg_nonneg, neg_eq_zero] at hv hvB
  exact ⟨u, v, hu, hv, huB, hvB⟩

theorem exists_isPLHomeomorphOn_geometricLink_pair
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
    (hn : Module.finrank ℝ E = 3) (hn' : Module.finrank ℝ F = 3)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (K' : Geometry.SimplicialComplex ℝ F) [Finite K'.faces]
    {p : E} {p' : F} (hp : {p} ∈ K.faces) (hp' : {p'} ∈ K'.faces)
    (hK : K.space ∈ 𝓝 p) (hK' : K'.space ∈ 𝓝 p')
    (ℓ : E →L[ℝ] ℝ) (ℓ' : F →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0)
    (hpℓ : ℓ p = 0) (hpℓ' : ℓ' p' = 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ 0} ∨
      convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ ℓ x})
    (hside' : ∀ s ∈ K'.faces, convexHull ℝ (s : Set F) ⊆ {x | ℓ' x ≤ 0} ∨
      convexHull ℝ (s : Set F) ⊆ {x | 0 ≤ ℓ' x})
    {J : Set E} {J' : Set F} (hJ : IsPLSphere 1 J) (hJ' : IsPLSphere 1 J')
    (hJK : J ⊆ (SimplicialComplex.geometricLink K {p}).space)
    (hJK' : J' ⊆ (SimplicialComplex.geometricLink K' {p'}).space)
    {a b : E} {a' b' : F} (hab : a ≠ b) (hab' : a' ≠ b')
    (hzero : J ∩ {x | ℓ x = 0} = {a, b}) (hzero' : J' ∩ {x | ℓ' x = 0} = {a', b'})
    (hpos : ∃ x ∈ J, 0 < ℓ x) (hneg : ∃ x ∈ J, ℓ x < 0)
    (hpos' : ∃ x ∈ J', 0 < ℓ' x) (hneg' : ∃ x ∈ J', ℓ' x < 0) :
    ∃ f : E → F, IsPLHomeomorphOn f (SimplicialComplex.geometricLink K {p}).space
        (SimplicialComplex.geometricLink K' {p'}).space ∧
      f '' J = J' ∧
      f '' ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = 0}) =
        (SimplicialComplex.geometricLink K' {p'}).space ∩ {x | ℓ' x = 0} ∧
      f '' ((SimplicialComplex.geometricLink K {p}).space ∩ {x | 0 ≤ ℓ x}) =
        (SimplicialComplex.geometricLink K' {p'}).space ∩ {x | 0 ≤ ℓ' x} ∧
      f '' ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x ≤ 0}) =
        (SimplicialComplex.geometricLink K' {p'}).space ∩ {x | ℓ' x ≤ 0} ∧
      f a = a' ∧ f b = b' := by
  obtain ⟨u, v, hu, hv, huB, hvB⟩ := exists_geometricLink_disk_pair hn K hp hK ℓ hℓ hpℓ hside
  obtain ⟨u', v', hu', hv', huB', hvB'⟩ :=
    exists_geometricLink_disk_pair hn' K' hp' hK' ℓ' hℓ' hpℓ' hside'
  obtain ⟨γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1⟩ :=
    exists_isPLHomeomorphOn_Icc_inter_of_fiber_pair hJ ℓ.continuous.continuousOn hzero hab hpos hneg
  obtain ⟨γ', δ', hγ', hδ', hγ'0, hγ'1, hδ'0, hδ'1⟩ :=
    exists_isPLHomeomorphOn_Icc_inter_of_fiber_pair hJ' ℓ'.continuous.continuousOn hzero' hab' hpos'
        hneg'
  have hPJ := (halfSpace_inter_fiber hJK ℓ).1.trans hzero
  have hQJ := (halfSpace_inter_fiber hJK ℓ).2.trans hzero
  have hPJ' := (halfSpace_inter_fiber hJK' ℓ').1.trans hzero'
  have hQJ' := (halfSpace_inter_fiber hJK' ℓ').2.trans hzero'
  obtain ⟨G, hG, hGJ, hGA, hGB, hGP, hGQ, hG0, hG1⟩ :=
    exists_isPLHomeomorphOn_disk_pair_map_crosscuts hu hv huB hvB (inter_halfSpace_inter _ ℓ)
      hu' hv' huB' hvB' (inter_halfSpace_inter _ ℓ') hγ hδ
      (inter_subset_inter_left _ hJK) (inter_subset_inter_left _ hJK)
      (by rwa [hγ0, hγ1]) (by rwa [hδ0, hδ1]) (hδ0.trans hγ0.symm) (hδ1.trans hγ1.symm)
      hγ' hδ' (inter_subset_inter_left _ hJK') (inter_subset_inter_left _ hJK')
      (by rwa [hγ'0, hγ'1]) (by rwa [hδ'0, hδ'1]) (hδ'0.trans hγ'0.symm) (hδ'1.trans hγ'1.symm)
  rw [union_halfSpace_inter, union_halfSpace_inter] at hG
  rw [hγ0, hγ'0] at hG0
  rw [hγ1, hγ'1] at hG1
  refine ⟨G, hG, ?_, hGJ, hGA, hGB, hG0, hG1⟩
  calc
    G '' J = G '' ((J ∩ {x | 0 ≤ ℓ x}) ∪ (J ∩ {x | ℓ x ≤ 0})) := by rw [union_halfSpace_inter]
    _ = (J' ∩ {x | 0 ≤ ℓ' x}) ∪ (J' ∩ {x | ℓ' x ≤ 0}) := by rw [image_union, hGP, hGQ]
    _ = J' := union_halfSpace_inter J' ℓ'

end DifferentialGeometry.Topology.PiecewiseLinear

end LinkPair
