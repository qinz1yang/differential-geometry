/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import Mathlib.RingTheory.Finiteness.Prod
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialApproximationTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalCircle
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalMonodromy
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
public import DifferentialGeometry.Topology.PiecewiseLinear.PLManifoldTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.BallIntersectionBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodCycle

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
private theorem image_slab_ends_subset_boundaryComplex
    {P : Set E} (hP : IsPLBall 2 P) {a b : ℝ} (hab : a < b)
    (K : Geometry.SimplicialComplex ℝ F) [Finite K.faces]
    {f : E × ℝ → F} (hf : IsPLHomeomorphOn f (P ×ˢ Icc a b) K.space) :
    f '' (P ×ˢ {a}) ⊆ (boundaryComplex 3 K).space ∧
      f '' (P ×ˢ {b}) ⊆ (boundaryComplex 3 K).space := by
  let _ : DecidableEq E := Classical.decEq _
  let _ : DecidableEq F := Classical.decEq _
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hQ : IsPLBall 2 Q.space := hQspace.symm ▸ hP
  have hprod := isPLBall_three_prod hP (isPLBall_Icc hab)
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  have hbd := boundaryComplex_space_prism Q hQ hab R (hQspace.symm ▸ hRspace)
  rw [hQspace] at hbd
  have hfR : IsPLHomeomorphOn f R.space K.space := hRspace.symm ▸ hf
  rw [boundaryComplex_space_of_isPLHomeomorphOn R K hR.isCombinatorialManifoldWithBoundary hfR,
    hbd]
  exact ⟨image_mono (fun _ hx => Or.inl ⟨hx.1, Or.inl hx.2⟩),
    image_mono (fun _ hx => Or.inl ⟨hx.1, Or.inr hx.2⟩)⟩

namespace IsCylindricalDiagram

variable {f : E × ℝ → F} {P : Set E} {S : Set F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem image_strip_inter_ends (h : IsCylindricalDiagram f P S) {b c : ℝ} (hb : 0 ≤ b)
    (hbc : b < c) (hc : c ≤ 1) :
    f '' (P ×ˢ Icc 0 b) ∩ f '' (P ×ˢ Icc c 1) = f '' (P ×ˢ {0}) := by
  apply Subset.antisymm
  · rintro z ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
    rcases h.eq_or_endpoints x ⟨hx.1, hx.2.1, hx.2.2.trans (hbc.le.trans hc)⟩
      y ⟨hy.1, hb.trans (hbc.le.trans hy.2.1), hy.2.2⟩ hyx.symm with hxy | hends | hends
    · have h2 : x.2 = y.2 := congrArg Prod.snd hxy
      linarith [hx.2.2, hy.2.1]
    · exact ⟨x, ⟨hx.1, hends.1⟩, rfl⟩
    · linarith [hx.2.2, hends.1]
  · rintro z ⟨x, hx, rfl⟩
    have hx0 : x.2 = 0 := hx.2
    refine ⟨⟨x, ⟨hx.1, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_Icc, hx0]
      exact ⟨le_rfl, hb⟩
    · have htop : f x ∈ f '' (P ×ˢ {1}) := by
        rw [h.image_top_eq_bottom]
        exact ⟨x, hx, rfl⟩
      have hsub : P ×ˢ ({1} : Set ℝ) ⊆ P ×ˢ Icc c 1 := by
        rintro y ⟨hyP, hy1⟩
        refine ⟨hyP, ?_⟩
        rw [mem_Icc, show y.2 = 1 from hy1]
        exact ⟨hc, le_rfl⟩
      exact image_mono hsub htop

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem apply_notMem_image_strip (h : IsCylindricalDiagram f P S) {x : E × ℝ}
    (hx : x ∈ P ×ˢ Icc 0 1) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hxab : x.2 ∉ Icc a b)
    (hend : 0 ∈ Icc a b ∨ 1 ∈ Icc a b → 0 < x.2 ∧ x.2 < 1) : f x ∉ f '' (P ×ˢ Icc a b) := by
  rintro ⟨y, hy, hyx⟩
  rcases h.eq_or_endpoints y ⟨hy.1, ha.trans hy.2.1, hy.2.2.trans hb⟩ x hx hyx with
    hxy | hends | hends
  · apply hxab
    rw [← hxy]
    exact hy.2
  · have h0 : (0 : ℝ) ∈ Icc a b := by
      rw [← hends.1]
      exact hy.2
    linarith [hends.2, (hend (Or.inl h0)).2]
  · have h1 : (1 : ℝ) ∈ Icc a b := by
      rw [← hends.1]
      exact hy.2
    linarith [hends.2, (hend (Or.inr h1)).1]

omit [FiniteDimensional ℝ F] in
private theorem isClosed_image_strip (h : IsCylindricalDiagram f P S) (hP : IsCompact P) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) : IsClosed (f '' (P ×ˢ Icc a b)) :=
  ((hP.prod isCompact_Icc).image_of_continuousOn
    (h.isPiecewiseAffineOn.continuousOn.mono fun _ hx =>
      ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩)).isClosed

open Classical in
private theorem exists_simplicialComplex_slab (h : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hne : 0 < a ∨ b < 1) :
    ∃ C : Geometry.SimplicialComplex ℝ F, C.faces.Finite ∧ C.space = f '' (P ×ˢ Icc a b) ∧
      IsPLBall 3 C.space ∧ f '' (P ×ˢ {a}) ⊆ (boundaryComplex 3 C).space ∧
        f '' (P ×ˢ {b}) ⊆ (boundaryComplex 3 C).space := by
  have hg := h.isPLHomeomorphOn_strip hP.isPolyhedron ha hb hne
  have hC := (isPLBall_three_prod hP (isPLBall_Icc hab)).of_isPLHomeomorphOn hg
  obtain ⟨C, hCfin, hCsp⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite C.faces := hCfin.to_subtype
  have hends := image_slab_ends_subset_boundaryComplex hP hab C (hCsp.symm ▸ hg)
  exact ⟨C, hCfin, hCsp, hCsp.symm ▸ hC, hends.1, hends.2⟩

open Classical in
private theorem isCombinatorialManifoldWithBoundary_of_cylindrical
    {f : E × ℝ → F} {P : Set E} (M : Geometry.SimplicialComplex ℝ F) [Finite M.faces]
    (h : IsCylindricalDiagram f P M.space) (hP : IsPLBall 2 P) :
    IsCombinatorialManifoldWithBoundary 3 M := by
  have hPc : IsCompact P := hP.isPolyhedron.isCompact
  obtain ⟨C₀, hC₀fin, hC₀sp, hC₀, hC₀lo, -⟩ := h.exists_simplicialComplex_slab hP le_rfl
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) (Or.inr (by norm_num))
  obtain ⟨C₁, hC₁fin, hC₁sp, -, -, -⟩ := h.exists_simplicialComplex_slab hP
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num)
    (Or.inl (by norm_num))
  obtain ⟨C₂, hC₂fin, hC₂sp, hC₂, -, hC₂hi⟩ := h.exists_simplicialComplex_slab hP
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) le_rfl
    (Or.inl (by norm_num))
  let _ : Finite C₀.faces := hC₀fin.to_subtype
  let _ : Finite C₁.faces := hC₁fin.to_subtype
  let _ : Finite C₂.faces := hC₂fin.to_subtype
  have h02 : C₀.space ∩ C₂.space = f '' (P ×ˢ {0}) := by
    rw [hC₀sp, hC₂sp]
    exact h.image_strip_inter_ends (by norm_num) (by norm_num) (by norm_num)
  have hD₀ : IsPLBall 2 (f '' (P ×ˢ {0})) :=
    hP.of_isPLHomeomorphOn (h.isPLHomeomorphOn_slice hP.isPolyhedron (by norm_num))
  have hC₂top : f '' (P ×ˢ {0}) ⊆ (boundaryComplex 3 C₂).space := by
    rw [← h.image_top_eq_bottom]
    exact hC₂hi
  have hunion : C₀.space ∪ C₁.space ∪ C₂.space = M.space := by
    rw [hC₀sp, hC₁sp, hC₂sp, ← image_union, ← image_union, ← prod_union, ← prod_union,
      Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3),
      Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1),
      h.image_eq]
  have hseam : IsPLBall 3 (C₀.space ∪ C₂.space) :=
    isPLBall_union_of_boundary_disk C₀ C₂ hC₀ hC₂ (h02 ▸ hD₀) (h02 ▸ hC₀lo) (h02 ▸ hC₂top)
  have hprod := isPLBall_three_prod hP (isPLBall_Icc (by norm_num : (1 / 4 : ℝ) < 3 / 4))
  have hmid : IsPLBall 3 (f '' (P ×ˢ Icc (1 / 4) (3 / 4))) :=
    hprod.of_isPLHomeomorphOn (h.isPLHomeomorphOn_strip hP.isPolyhedron (by norm_num)
      (by norm_num) (Or.inl (by norm_num)))
  refine isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods (n := 2) M ?_
  intro p hp
  rw [← h.image_eq] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  by_cases hxm : 1 / 4 < x.2 ∧ x.2 < 3 / 4
  · refine ⟨f '' (P ×ˢ Icc (1 / 4) (3 / 4)), hmid, ?_, ?_⟩
    · rw [← h.image_eq]
      exact image_mono (prod_mono subset_rfl (Icc_subset_Icc (by norm_num) (by norm_num)))
    · refine mem_nhdsWithin.mpr ⟨(f '' (P ×ˢ Icc 0 (1 / 4)) ∪ f '' (P ×ˢ Icc (3 / 4) 1))ᶜ,
        ((h.isClosed_image_strip hPc le_rfl (by norm_num)).union
          (h.isClosed_image_strip hPc (by norm_num) le_rfl)).isOpen_compl, ?_, ?_⟩
      · rw [mem_compl_iff, mem_union, not_or]
        exact ⟨h.apply_notMem_image_strip hx le_rfl (by norm_num)
            (fun hmem => by linarith [hmem.2, hxm.1])
            (fun _ => ⟨by linarith [hxm.1], by linarith [hxm.2]⟩),
          h.apply_notMem_image_strip hx (by norm_num) le_rfl
            (fun hmem => by linarith [hmem.1, hxm.2])
            (fun _ => ⟨by linarith [hxm.1], by linarith [hxm.2]⟩)⟩
      · rintro y ⟨hyK, hyS⟩
        rw [mem_compl_iff, mem_union, not_or] at hyK
        rw [← h.image_eq] at hyS
        obtain ⟨z, hz, rfl⟩ := hyS
        by_cases hz1 : z.2 ≤ 1 / 4
        · exact (hyK.1 ⟨z, ⟨hz.1, hz.2.1, hz1⟩, rfl⟩).elim
        · by_cases hz2 : 3 / 4 ≤ z.2
          · exact (hyK.2 ⟨z, ⟨hz.1, hz2, hz.2.2⟩, rfl⟩).elim
          · exact ⟨z, ⟨hz.1, (not_le.mp hz1).le, (not_le.mp hz2).le⟩, rfl⟩
  · have hx' : x.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) := fun hmem =>
      hxm ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    refine ⟨C₀.space ∪ C₂.space, hseam, ?_, ?_⟩
    · rw [← hunion]
      exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
    · refine mem_nhdsWithin.mpr
        ⟨C₁.spaceᶜ, (isPolyhedron_space C₁).isClosed.isOpen_compl, ?_, ?_⟩
      · rw [mem_compl_iff, hC₁sp]
        exact h.apply_notMem_image_strip hx (by norm_num) (by norm_num) hx'
          (fun hend => by norm_num at hend)
      · rintro y ⟨hyC, hyS⟩
        rw [← hunion] at hyS
        rcases hyS with (hy | hy) | hy
        · exact Or.inl hy
        · exact (hyC hy).elim
        · exact Or.inr hy

open Classical in
theorem isPLPseudoIsotopicToId_endMap (hP : IsPLBall 2 P)
    (M : Geometry.SimplicialComplex ℝ F) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hor : IsOrientable 3 M)
    (hf : IsCylindricalDiagram f P M.space) {u : E → E}
    (hu : IsPLHomeomorphOn u P P) (hfu : ∀ x ∈ P, f (x, 0) = f (u x, 1)) :
    IsPLPseudoIsotopicToId u P := by
  obtain ⟨D, hDfin, hDspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  have hD : IsPLBall 2 D.space := hDspace.symm ▸ hP
  have hf' : IsCylindricalDiagram f D.space M.space := hDspace.symm ▸ hf
  have hu' : IsPLHomeomorphOn u D.space D.space := by rwa [hDspace]
  have hfu' : ∀ x ∈ D.space, f (x, 0) = f (u x, 1) := by rwa [hDspace]
  have hpos := hf'.boundary_isPLCirclePositive_of_bottom_eq_top D M hD hM hor hu' hfu'
  have h := isPLPseudoIsotopicToId_of_boundary_isPLCirclePositive D hD hu' hpos
  rwa [hDspace] at h

theorem exists_endMap_id_of_isOrientable (hP : IsPLBall 2 P)
    (M : Geometry.SimplicialComplex ℝ F) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hor : IsOrientable 3 M)
    (hf : IsCylindricalDiagram f P M.space) :
    ∃ g : E × ℝ → F, IsCylindricalDiagram g P M.space ∧
      ∀ x ∈ P, g (x, 0) = g (x, 1) := by
  obtain ⟨u, hu, hfu⟩ := hf.exists_isPLHomeomorphOn_endMap hP.isPolyhedron
  exact hf.exists_endMap_id_of_pseudoIsotopicToId hu hfu
    (hf.isPLPseudoIsotopicToId_endMap hP M hM hor hu hfu)
    hP.isPolyhedron.isPLHomeomorphOn_id

theorem isPLPseudoIsotopicToId_endMap_of_finrank_eq_three
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P)
    (hdim : Module.finrank ℝ F = 3) {u : E → E}
    (hu : IsPLHomeomorphOn u P P) (hfu : ∀ x ∈ P, f (x, 0) = f (u x, 1)) :
    IsPLPseudoIsotopicToId u P := by
  classical
  have hS : IsPolyhedron S := by
    rw [← hf.image_eq]
    exact hf.isPiecewiseAffineOn.isPolyhedron_image
      (hP.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
  obtain ⟨M, hMfin, hMsp⟩ := hS.exists_simplicialComplex
  let _ : Finite M.faces := hMfin.to_subtype
  have hfM : IsCylindricalDiagram f P M.space := hMsp.symm ▸ hf
  have hM := hfM.isCombinatorialManifoldWithBoundary_of_cylindrical M hP
  obtain ⟨T, -, hTcard, hMT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space M).isCompact.isBounded
  have hor : IsOrientable 3 M := isOrientable_of_space_subset_convexHull M hM T hTcard
    (hMT.trans (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull T))
  exact hfM.isPLPseudoIsotopicToId_endMap hP M hM hor hu hfu

end IsCylindricalDiagram

theorem exists_isPLHomeomorphOn_of_isOrientable_cylindricalDiagrams
    {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {P : Set E} {Q : Set E'} (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q)
    (M : Geometry.SimplicialComplex ℝ F) (N : Geometry.SimplicialComplex ℝ G)
    [Finite M.faces] [Finite N.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (horM : IsOrientable 3 M) (horN : IsOrientable 3 N)
    {f : E × ℝ → F} {g : E' × ℝ → G}
    (hf : IsCylindricalDiagram f P M.space) (hg : IsCylindricalDiagram g Q N.space) :
    ∃ H : F → G, IsPLHomeomorphOn H M.space N.space := by
  obtain ⟨u, hu, hfu⟩ := hf.exists_isPLHomeomorphOn_endMap hP.isPolyhedron
  obtain ⟨v, hv, hgv⟩ := hg.exists_isPLHomeomorphOn_endMap hQ.isPolyhedron
  have hisof := hf.isPLPseudoIsotopicToId_endMap hP M hM horM hu hfu
  have hisog := hg.isPLPseudoIsotopicToId_endMap hQ N hN horN hv hgv
  have hQpoly := hQ.isPolyhedron
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact exists_isPLHomeomorphOn_of_endMaps_pseudoIsotopicToId hf hg
    hQpoly hu hv hfu hgv hisof hisog (hq.symm.trans hp)

open Classical in
theorem exists_cylindricalDiagram_derivedNeighborhood_circle_eq_ends
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) (hor : IsOrientable 3 K) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsCylindricalDiagram φ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (derivedNeighborhood K L).space ∧
        ∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), φ (x, 0) = φ (x, 1) := by
  let _ : Finite (derivedNeighborhood K L).faces :=
    (derivedNeighborhood_faces_finite K L).to_subtype
  obtain ⟨horN, f, hf⟩ := exists_cylindricalDiagram_isOrientable_derivedNeighborhood_circle
    K L hK hLK hL hconn hor
  exact hf.exists_endMap_id_of_isOrientable (isPLBall_stdSimplex 2)
    (derivedNeighborhood K L) (hK.derivedNeighborhood L) horN

end DifferentialGeometry.Topology.PiecewiseLinear
