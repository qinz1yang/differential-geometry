/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.AmbientPointMove
public import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
public import DifferentialGeometry.Topology.PiecewiseLinear.ConePairExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.image_openSimplex_eq_interior {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f : (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P) :
    f '' Analysis.Convex.openSimplex (stdVertices n) = interior P := by
  have hP : IsPLBall (n + 1) P := ⟨f, hf⟩
  rw [hf.image_openSimplex_stdVertices, hf.image_stdSimplexBoundary_eq_frontier,
    hP.isPolyhedron.isCompact.isClosed.frontier_eq, sdiff_sdiff_cancel_left interior_subset]

theorem isConnected_interior_of_isPLBall {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hP : IsPLBall (n + 1) P) : IsConnected (interior P) :=
  hP.isConnected_interior_of_finrank (by simp)

theorem IsPLHomeomorphOn.image_stdSimplexBoundary_eq_boundaryComplex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {m : ℕ}
    {P : Set E} {g : (Fin (m + 2) → ℝ) → E} (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) P)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : K.space = P) :
    g '' stdSimplexBoundary (m + 1) = (boundaryComplex (m + 1) K).space := by
  have hgK : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) K.space := hK.symm ▸ hg
  rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hgK, simplexBoundary_stdVertices_space]

theorem IsPLBall.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq_of_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {P : Set E} (hP : IsPLBall (n + 1) P) {p : E} (hp : p ∈ interior P) :
    ∃ f : (Fin (n + 2) → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P ∧
        f (stdCenter n) = p := by
  classical
  let _ : DecidableEq E := Classical.decEq E
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall (n + 1) K.space := hKP.symm ▸ hP
  have hpK : p ∈ interior K.space := by simpa [hKP] using hp
  have hfin : Module.finrank ℝ E = n + 1 := by
    have hle : Module.finrank ℝ E ≤ n + 1 := by
      obtain ⟨s, hs, hcard, -⟩ := exists_face_card_eq_finrank_succ_of_mem_closure K
        isOpen_interior (interior_subset) (subset_closure hpK)
      have hsle := card_le_of_isPLBall K hK hs
      omega
    have hge : n + 1 ≤ Module.finrank ℝ E := by
      obtain ⟨x, hx⟩ := IsPLBall.nonempty hP
      have hxK : x ∈ K.space := by simpa [hKP] using hx
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
      obtain ⟨t, ht, hst, hcard⟩ := exists_face_superset_card_eq_of_isPLBall K hK hs
      have hcardle := (K.indep ht).card_le_finrank_succ
      have hcardle' : t.card ≤
          Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) + 1 := by
        simpa using hcardle
      rw [hcard] at hcardle'
      have hrankle : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) ≤
          Module.finrank ℝ E := by
        simpa using Submodule.finrank_mono
          (le_top : vectorSpan ℝ (Set.range ((↑) : t → E)) ≤ ⊤)
      omega
    omega
  have hfront : frontier K.space = (boundaryComplex (n + 1) K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (n := n) hfin K
      hK.isCombinatorialManifoldWithBoundary
  have hPkeep := hP
  obtain ⟨f, hf⟩ := hPkeep
  have hcenterS : stdCenter n ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex n)
  have hcenterB : stdCenter n ∉ stdSimplexBoundary (n + 1) := by
    intro hb
    have hbS : stdCenter n ∈
        (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space := by
      rwa [simplexBoundary_stdVertices_space]
    rw [simplexBoundary_space (stdVertices n) (stdVertices_affineIndependent n)
      (two_le_card_stdVertices n)] at hbS
    exact notMem_boundary_of_mem_openSimplex (stdVertices_affineIndependent n)
      (stdCenter_mem_openSimplex n) hbS
  have himage : f (stdCenter n) ∉ f '' stdSimplexBoundary (n + 1) := by
    rintro ⟨y, hy, hyeq⟩
    have hyB : y ∈
        (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space := by
      rwa [simplexBoundary_stdVertices_space]
    have hyS : y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
      simplexBoundary_stdVertices_space_subset n hyB
    have hyc : y = stdCenter n := hf.bijOn.injOn hyS hcenterS hyeq
    exact hcenterB (hyc ▸ hy)
  have hc0notB : f (stdCenter n) ∉ (boundaryComplex (n + 1) K).space := by
    rw [← IsPLHomeomorphOn.image_stdSimplexBoundary_eq_boundaryComplex hf K hKP]
    exact himage
  have hc0K : f (stdCenter n) ∈ K.space := by
    rw [hKP]
    exact hf.bijOn.mapsTo hcenterS
  have hc0notF : f (stdCenter n) ∉ frontier K.space := by
    rwa [hfront]
  have hc0 : f (stdCenter n) ∈ interior K.space := by
    by_contra hi
    exact hc0notF (by
      rw [hK.isPolyhedron.isClosed.frontier_eq]
      exact ⟨hc0K, hi⟩)
  have hc0P : f (stdCenter n) ∈ interior P := by simpa [hKP] using hc0
  have hconnP : IsConnected (interior P) := IsPLBall.isConnected_interior_of_finrank hfin hP
  obtain ⟨h, hh, hfix, hhp⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl
    isOpen_interior hconnP.isPreconnected hc0P hp
  have hint : h '' interior P = interior P := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      by_contra hy
      have h2 : h x = x := h.injective (hfix hy)
      exact hy (by rw [h2]; exact hx)
    · intro y hy
      refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
      by_contra hx
      have h1 := hfix hx
      rw [h.apply_symm_apply, id_eq] at h1
      exact hx (by rw [← h1]; exact hy)
  have hcl : closure (interior P) = P := IsPLBall.closure_interior_of_finrank hfin hP
  have hPP : h '' P = P :=
    calc h '' P = h '' closure (interior P) := by rw [hcl]
      _ = closure (h '' interior P) := h.image_closure _
      _ = closure (interior P) := by rw [hint]
      _ = P := hcl
  have hhP : IsPLHomeomorphOn h P P := by
    have hres := hh.restrict hP.isPolyhedron (subset_univ P)
    rwa [hPP] at hres
  exact ⟨h ∘ f, hf.trans hhP, hhp⟩

theorem IsPLBall.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPLBall (n + 1) P)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ interior P) :
    ∃ f : (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)),
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P ∧ f (stdCenter n) = p := by
  exact hP.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq_of_interior hp

theorem IsPLBall.exists_isPLHomeomorphOn_coneSet_of_mem_interior {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPLBall (n + 1) P)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ interior P) :
    ∃ f : (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)),
      IsPLHomeomorphOn f
          (coneSet (stdCenter n)
            (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space) P ∧
        f (stdCenter n) = p := by
  obtain ⟨f, hf, hfc⟩ :=
    hP.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq_of_interior hp
  refine ⟨f, ?_, hfc⟩
  rwa [← coneComplex_space_eq_coneSet (isConeBase_std n), coneComplex_std_space]

theorem IsPLHomeomorphOn.exists_stdCenter_eq_of_mem_image_openSimplex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {P : Set E}
    {g : (Fin (m + 2) → ℝ) → E} (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) P)
    {x : E} (hx : x ∈ g '' Analysis.Convex.openSimplex (stdVertices m)) :
    ∃ f : (Fin (m + 2) → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) P ∧ f (stdCenter m) = x := by
  obtain ⟨T, hT, hTcard, -, -, -⟩ :=
    exists_affineIndependent_openSimplex_subset (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)
      (by simp) 0 Filter.univ_mem
  have hC : IsPLBall (m + 1) (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  obtain ⟨u, hu⟩ := id hC
  obtain ⟨y, hy, rfl⟩ := hx
  have hyS : y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2)) := openSimplex_stdVertices_subset_stdSimplex hy
  have hz : u y ∈ interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    rw [← hu.image_openSimplex_eq_interior]
    exact mem_image_of_mem u hy
  obtain ⟨f₀, hf₀, hf₀c⟩ :=
    hC.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq_of_interior hz
  refine ⟨g ∘ (Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) ∘ f₀),
    (hf₀.trans hu.symm).trans hg, ?_⟩
  change g (Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) (f₀ (stdCenter m))) = g y
  rw [hf₀c, hu.bijOn.invOn_invFunOn.1 hyS]

theorem IsPLHomeomorphOn.image_openSimplex_eq_sdiff_boundaryComplex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {m : ℕ}
    {P : Set E} {g : (Fin (m + 2) → ℝ) → E} (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) P)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : K.space = P) :
    g '' Analysis.Convex.openSimplex (stdVertices m) = P \ (boundaryComplex (m + 1) K).space := by
  rw [hg.image_openSimplex_stdVertices, hg.image_stdSimplexBoundary_eq_boundaryComplex K hK]

theorem IsPLBall.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq_of_notMem_boundaryComplex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E]
    {m : ℕ} {P : Set E} (hP : IsPLBall (m + 1) P)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : K.space = P) {x : E} (hx : x ∈ P \ (boundaryComplex (m + 1) K).space) :
    ∃ f : (Fin (m + 2) → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) P ∧ f (stdCenter m) = x := by
  obtain ⟨g, hg⟩ := hP
  refine hg.exists_stdCenter_eq_of_mem_image_openSimplex ?_
  rw [hg.image_openSimplex_eq_sdiff_boundaryComplex K hK]
  exact hx

end DifferentialGeometry.Topology.PiecewiseLinear
