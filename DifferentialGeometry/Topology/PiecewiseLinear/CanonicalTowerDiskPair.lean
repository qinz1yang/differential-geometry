/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerInnermostSeam
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSeamDiskPair

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCanonicalTower.exists_innermost_disk_pair_with_trace
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart)
    (hannuliEq : d.annuliEq) (hsubsetW : d.subsetW) (hsubsetInterior : d.subsetInterior)
    (hcenterMemInterior : d.centerMemInterior) (hclosureLower : d.closureLower)
    (hclosureUpper : d.closureUpper) (hlocallyFinite : d.locallyFinite)
    (i : ℤ) {a b : E3} (havoid : Disjoint (d.φ '' d.S (2 * i)) ({a, b} : Set E3))
    (hnull : ∃ G ∈ evenTorusSeams d.T'' i, boundsDiskIn G (d.T'' (2 * i))) :
    ∃ (j : ℤ) (Δ U D₁ D₂ : Set E3) (r r₁ r₂ : (Fin 3 → ℝ) → E3),
      (j = i - 1 ∨ j = i) ∧
      r '' stdSimplexBoundary 2 ∈ traceCircles (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) ∧
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ d.T'' (2 * i) ∧
      IsOpen U ∧ Δ ⊆ U ∧ U ⊆ d.I ∧ U ⊆ d.φ '' d.S (2 * i) ∧
      Disjoint U ({d.P', a, b} : Set E3) ∧
      Disjoint (initialSurface d.S'' d.T'' d.P' \ (d.T'' (2 * i) ∪ canonicalOddPiece d.S'' d.T'' j)) U ∧
      IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      IsPLHomeomorphOn r₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂ ∧
      Δ ⊆ D₁ \ r₁ '' stdSimplexBoundary 2 ∧ Δ ⊆ D₂ \ r₂ '' stdSimplexBoundary 2 ∧
      D₁ ∩ D₂ = Δ ∧ D₁ ∩ d.T'' (2 * i) = Δ ∧ D₂ ⊆ d.T'' (2 * i) ∧
      D₁ ∪ D₂ ⊆ initialSurface d.S'' d.T'' d.P' ∩ U ∧
      D₁ ∪ D₂ ∈ 𝓝ˢ[initialSurface d.S'' d.T'' d.P'] Δ ∧
      U ∩ canonicalOddPiece d.S'' d.T'' j ∩ d.T'' (2 * i) ⊆ r '' stdSimplexBoundary 2  := by
  classical
  let tw : IsCanonicalTower d.φ d.Pt d.Dp d.Dpint d.J d.A d.S d.T d.S'' d.T'' d.Dimg d.Dbdimg d.W d.I d.P' :=
    CanonicalTowerData.toIsCanonicalTower d hconfig hapart hannuliEq hsubsetW hsubsetInterior
      hcenterMemInterior hclosureLower hclosureUpper hlocallyFinite
  have hboundary_outer : ∀ n : ℤ, d.T'' n ⊆ d.φ '' d.S n := fun n =>
    (IsCanonicalTower.boundary_subset_solid d hconfig n).trans
      (IsCanonicalTower.solid_subset_outer d hconfig n)
  have hTpoly : ∀ n : ℤ, IsPolyhedron (d.T'' n) := fun n => by
    rw [IsCanonicalTower.boundary_eq d hconfig n]
    exact (IsCanonicalTower.solid_isPolyhedron d hconfig n).frontier
  obtain ⟨G, Δ, Ω, r, hG, hr, hΔT, hrG, hΩ, hΔΩ, hΩI, hΩouter, hΩavoid, hΩseam⟩ :=
    tw.exists_innermost_seam_neighborhood i havoid hnull
  obtain ⟨j, hj, hGtrace⟩ : ∃ j : ℤ, (j = i - 1 ∨ j = i) ∧
      G ∈ traceCircles (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) := by
    rcases hG with hG | hG
    · refine ⟨i - 1, Or.inl rfl, ?_⟩
      have heq : traceCircles (canonicalOddPiece d.S'' d.T'' (i - 1)) (d.T'' (2 * i)) =
          traceCircles (d.T'' (2 * i - 1)) (d.T'' (2 * i)) := by
        unfold traceCircles
        rw [IsCanonicalTower.oddPiece_inter_even d hconfig hapart, show 2 * (i - 1) + 1 = 2 * i - 1 by omega]
      rwa [heq]
    · refine ⟨i, Or.inr rfl, ?_⟩
      simpa only [traceCircles, IsCanonicalTower.oddPiece_inter_even d hconfig hapart, inter_comm] using hG
  have hGodd : G ⊆ d.T'' (2 * j + 1) := fun x hx => (traceCircles_subset hGtrace hx).1.1
  have hGΔ : G ⊆ Δ := by
    rw [← hrG]
    exact (image_mono (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hseam : ∀ k : ℤ, (k = i - 1 ∨ k = i) → ∀ x ∈ d.T'' (2 * i),
      x ∈ d.T'' (2 * k + 1) → ∃ H ∈ evenTorusSeams d.T'' i, x ∈ H := by
    intro k hk x hxE hxO
    rcases hk with hk | hk
    · subst k
      have hxO' : x ∈ d.T'' (2 * i - 1) := by
        rwa [show 2 * (i - 1) + 1 = 2 * i - 1 by omega] at hxO
      have hcover := IsCanonicalTower.traceCircles_cover d hconfig (2 * i - 1)
      simp only [sub_add_cancel] at hcover
      obtain ⟨H, hH, hxH⟩ := mem_iUnion₂.mp (hcover.subset ⟨hxO', hxE⟩)
      exact ⟨H, Or.inl hH, hxH⟩
    · subst k
      obtain ⟨H, hH, hxH⟩ := mem_iUnion₂.mp ((IsCanonicalTower.traceCircles_cover d hconfig (2 * i)).subset ⟨hxE, hxO⟩)
      exact ⟨H, Or.inr hH, hxH⟩
  let k := 2 * i - 1 - j
  have hk : k = i - 1 ∨ k = i := by
    dsimp [k]
    rcases hj with hj | hj <;> omega
  have hsep : 2 ≤ |(2 * j + 1) - (2 * k + 1)| := by
    dsimp [k]
    rw [le_abs]
    rcases hj with hj | hj <;> omega
  have hΔother : Disjoint Δ (d.T'' (2 * k + 1)) := by
    apply disjoint_left.mpr
    intro x hxΔ hxOther
    obtain ⟨H, hH, hxH⟩ := hseam k hk x (hΔT hxΔ) hxOther
    by_cases hHG : H = G
    · exact disjoint_left.mp (hapart _ _ hsep)
        (hboundary_outer _ (hGodd (hHG ▸ hxH)))
        (hboundary_outer _ hxOther)
    · exact disjoint_left.mp (hΩseam H hH hHG) (hΔΩ hxΔ) hxH
  let U := Ω \ d.T'' (2 * k + 1)
  have hU : IsOpen U := hΩ.sdiff (hTpoly _).isClosed
  have hΔU : Δ ⊆ U := fun x hx => ⟨hΔΩ hx, fun hxO => disjoint_left.mp hΔother hx hxO⟩
  have hUouter : U ⊆ d.φ '' d.S (2 * i) := sdiff_subset.trans hΩouter
  have heven : ∀ x ∈ U, ∀ l : ℤ, x ∈ d.S'' (2 * l) → l = i := by
    intro x hxU l hxl
    by_contra hli
    exact disjoint_left.mp (hapart (2 * i) (2 * l) (by rw [le_abs]; omega))
      (hUouter hxU) (IsCanonicalTower.solid_subset_outer d hconfig _ hxl)
  have hodd : ∀ x ∈ U, ∀ l : ℤ, x ∈ d.T'' (2 * l + 1) → l = j := by
    intro x hxU l hxl
    have hadj : l = i - 1 ∨ l = i := by
      by_contra hne
      push Not at hne
      exact disjoint_left.mp (hapart (2 * i) (2 * l + 1) (by rw [le_abs]; omega))
        (hUouter hxU) (hboundary_outer _ hxl)
    by_contra hlj
    have hlk : l = k := by
      dsimp [k]
      rcases hadj with h | h <;> rcases hj with h' | h' <;> omega
    exact hxU.2 (hlk ▸ hxl)
  have hlocal : initialSurface d.S'' d.T'' d.P' ∩ U =
      (d.T'' (2 * i) ∪ canonicalOddPiece d.S'' d.T'' j) ∩ U := by
    rw [IsCanonicalTower.initialSurface_eq_iUnion d hconfig hapart]
    ext x
    constructor
    · rintro ⟨hx | hxP, hxU⟩
      · obtain ⟨l, hxl | hxl⟩ := mem_iUnion.mp hx
        · exact ⟨Or.inl (heven x hxU l (IsCanonicalTower.boundary_subset_solid d hconfig _ hxl) ▸ hxl), hxU⟩
        · exact ⟨Or.inr (hodd x hxU l hxl.1 ▸ hxl), hxU⟩
      · have hxP' : x = d.P' := hxP
        exact (disjoint_left.mp hΩavoid hxU.1 (Or.inl hxP')).elim
    · rintro ⟨hx | hx, hxU⟩
      · exact ⟨Or.inl (mem_iUnion.mpr ⟨i, Or.inl hx⟩), hxU⟩
      · exact ⟨Or.inl (mem_iUnion.mpr ⟨j, Or.inr hx⟩), hxU⟩
  have hclip : ∀ x ∈ U, x ∈ canonicalOddPiece d.S'' d.T'' j ↔
      x ∈ d.T'' (2 * j + 1) \ interior (d.S'' (2 * i)) := by
    intro x hxU
    rw [IsCanonicalTower.oddPiece_eq_sdiff_iUnion d hconfig hapart]
    constructor
    · intro hx
      exact ⟨hx.1, fun hxi => hx.2 (mem_iUnion.mpr ⟨i, hxi⟩)⟩
    · rintro ⟨hxT, hxI⟩
      refine ⟨hxT, ?_⟩
      intro hxAll
      obtain ⟨l, hxl⟩ := mem_iUnion.mp hxAll
      exact hxI (heven x hxU l (interior_subset hxl) ▸ hxl)
  have htrace : U ∩ d.T'' (2 * j + 1) ∩ d.T'' (2 * i) ⊆ G := by
    rintro x ⟨⟨hxU, hxO⟩, hxE⟩
    obtain ⟨H, hH, hxH⟩ := hseam j hj x hxE hxO
    by_cases hHG : H = G
    · exact hHG ▸ hxH
    · exact (disjoint_left.mp (hΩseam H hH hHG) hxU.1 hxH).elim
  have hΔodd : Δ ∩ d.T'' (2 * j + 1) = r '' stdSimplexBoundary 2 := by
    rw [hrG]
    exact Subset.antisymm (fun x hx => htrace ⟨⟨hΔU hx.1, hx.2⟩, hΔT hx.1⟩)
      (fun x hx => ⟨hGΔ hx, hGodd hx⟩)
  have hX : IsCombinatorialSolidTorus (d.S'' (2 * i)) := by
    simpa using (hconfig (2 * i)).isPolyhedralSolidTorus 0
  have hTodd : IsPLTorus (d.T'' (2 * j + 1)) := by
    have hS : IsCombinatorialSolidTorus (d.S'' (2 * j + 1)) := by
      simpa using (hconfig (2 * j + 1)).isPolyhedralSolidTorus 0
    rw [IsCanonicalTower.boundary_eq d hconfig]
    exact hS.isPLTorus_frontier
  have hcross : ∀ x ∈ r '' stdSimplexBoundary 2,
      HasPLCrossingAt (d.T'' (2 * j + 1)) (frontier (d.S'' (2 * i))) x := by
    intro x hx
    have hxG : x ∈ G := hrG ▸ hx
    have hxE : x ∈ d.T'' (2 * i) := hΔT (hGΔ hxG)
    have hxO := hGodd hxG
    rw [← IsCanonicalTower.boundary_eq d hconfig]
    rcases hj with hj | hj
    · have hi : 2 * j + 1 = 2 * i - 1 := by omega
      rw [hi] at hxO ⊢
      simpa using (hconfig (2 * i - 1)).crossing 0 x
        (by simpa using (show x ∈ d.T'' (2 * i - 1) ∩ d.T'' (2 * i) from ⟨hxO, hxE⟩))
    · subst j
      have h : HasPLCrossingAt (d.T'' (2 * i)) (d.T'' (2 * i + 1)) x := by
        simpa using (hconfig (2 * i)).crossing 0 x
          (by simpa using (show x ∈ d.T'' (2 * i) ∩ d.T'' (2 * i + 1) from ⟨hxE, hxO⟩))
      exact h.symm
  obtain ⟨D₁, D₂, r₁, r₂, hr₁, hr₂, hΔ₁, hΔ₂, hpair, hD₁T, hD₂T, -, hsub, hnear⟩ :=
    exists_disk_pair_of_crossing_torus_seam hX hTodd hr
      (by rwa [← IsCanonicalTower.boundary_eq d hconfig]) hΔodd hU hΔU
      (by simpa only [← IsCanonicalTower.boundary_eq d hconfig, hrG] using htrace) hcross
  have hlocal' : (frontier (d.S'' (2 * i)) ∪
      (d.T'' (2 * j + 1) \ interior (d.S'' (2 * i)))) ∩ U = initialSurface d.S'' d.T'' d.P' ∩ U := by
    rw [← IsCanonicalTower.boundary_eq d hconfig, hlocal]
    ext x
    constructor
    · rintro ⟨hx | hx, hxU⟩
      · exact ⟨Or.inl hx, hxU⟩
      · exact ⟨Or.inr ((hclip x hxU).mpr hx), hxU⟩
    · rintro ⟨hx | hx, hxU⟩
      · exact ⟨Or.inl hx, hxU⟩
      · exact ⟨Or.inr ((hclip x hxU).mp hx), hxU⟩
  refine ⟨j, Δ, U, D₁, D₂, r, r₁, r₂, hj, hrG.symm ▸ hGtrace, hr, hΔT,
    hU, hΔU, sdiff_subset.trans hΩI, hUouter,
    hΩavoid.mono_left sdiff_subset, ?_, hr₁, hr₂,
    hΔ₁, hΔ₂, hpair, ?_, ?_, hsub.trans hlocal'.subset, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨hxC, hxnot⟩ hxU
    exact hxnot (hlocal.subset ⟨hxC, hxU⟩).1
  · rwa [← IsCanonicalTower.boundary_eq d hconfig] at hD₁T
  · rwa [← IsCanonicalTower.boundary_eq d hconfig] at hD₂T
  · obtain ⟨O, hO, hΔO, hOD⟩ := mem_nhdsSetWithin.mp hnear
    refine mem_nhdsSetWithin.mpr ⟨O ∩ U, hO.inter hU, fun x hx => ⟨hΔO hx, hΔU hx⟩, ?_⟩
    rintro x ⟨hxOU, hxC⟩
    exact hOD ⟨hxOU.1, (hlocal'.symm.subset ⟨hxC, hxOU.2⟩).1⟩
  · rintro x ⟨⟨hxU, hxL⟩, hxT⟩
    rw [hrG]
    exact htrace ⟨⟨hxU, hxL.1⟩, hxT⟩

theorem IsCanonicalTower.exists_innermost_disk_pair
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart)
    (hannuliEq : d.annuliEq) (hsubsetW : d.subsetW) (hsubsetInterior : d.subsetInterior)
    (hcenterMemInterior : d.centerMemInterior) (hclosureLower : d.closureLower)
    (hclosureUpper : d.closureUpper) (hlocallyFinite : d.locallyFinite)
    (i : ℤ) {a b : E3} (havoid : Disjoint (d.φ '' d.S (2 * i)) ({a, b} : Set E3))
    (hnull : ∃ G ∈ evenTorusSeams d.T'' i, boundsDiskIn G (d.T'' (2 * i))) :
    ∃ (j : ℤ) (Δ U D₁ D₂ : Set E3) (r r₁ r₂ : (Fin 3 → ℝ) → E3),
      (j = i - 1 ∨ j = i) ∧
      r '' stdSimplexBoundary 2 ∈ traceCircles (canonicalOddPiece d.S'' d.T'' j) (d.T'' (2 * i)) ∧
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ d.T'' (2 * i) ∧
      IsOpen U ∧ Δ ⊆ U ∧ U ⊆ d.I ∧ U ⊆ d.φ '' d.S (2 * i) ∧
      Disjoint U ({d.P', a, b} : Set E3) ∧
      Disjoint (initialSurface d.S'' d.T'' d.P' \ (d.T'' (2 * i) ∪ canonicalOddPiece d.S'' d.T'' j)) U ∧
      IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      IsPLHomeomorphOn r₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂ ∧
      Δ ⊆ D₁ \ r₁ '' stdSimplexBoundary 2 ∧ Δ ⊆ D₂ \ r₂ '' stdSimplexBoundary 2 ∧
      D₁ ∩ D₂ = Δ ∧ D₁ ∩ d.T'' (2 * i) = Δ ∧ D₂ ⊆ d.T'' (2 * i) ∧
      D₁ ∪ D₂ ⊆ initialSurface d.S'' d.T'' d.P' ∩ U ∧
      D₁ ∪ D₂ ∈ 𝓝ˢ[initialSurface d.S'' d.T'' d.P'] Δ  := by
  obtain ⟨j, Δ, U, D₁, D₂, r, r₁, r₂, hj, hG, hr, hΔT, hU, hΔU, hUI, hUout,
      hUavoid, hR, hr₁, hr₂, hΔ₁, hΔ₂, hpair, hD₁T, hD₂T, hsub, hnear, -⟩ :=
    IsCanonicalTower.exists_innermost_disk_pair_with_trace d hconfig hapart hannuliEq hsubsetW hsubsetInterior hcenterMemInterior hclosureLower hclosureUpper hlocallyFinite i havoid hnull
  exact ⟨j, Δ, U, D₁, D₂, r, r₁, r₂, hj, hG, hr, hΔT, hU, hΔU, hUI, hUout,
    hUavoid, hR, hr₁, hr₂, hΔ₁, hΔ₂, hpair, hD₁T, hD₂T, hsub, hnear⟩
end DifferentialGeometry.Topology.PiecewiseLinear
