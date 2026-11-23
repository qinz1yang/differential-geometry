/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerSeams
public import DifferentialGeometry.Topology.Compactness.LocallyFinite

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem polyhedron_sdiff_interior {P Q : Set E3}
    (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) : IsPolyhedron (P \ interior Q) := by
  have heq : P \ interior Q = (P ∩ frontier Q) ∪ closure (P \ Q) := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hxP, hxI⟩
      by_cases hxQ : x ∈ Q
      · exact Or.inl ⟨hxP, (hQ.isClosed.frontier_eq).symm ▸ ⟨hxQ, hxI⟩⟩
      · exact Or.inr (subset_closure ⟨hxP, hxQ⟩)
    · refine union_subset (fun x hx => ⟨hx.1, hx.2.2⟩) ?_
      exact closure_minimal (fun x hx => ⟨hx.1, fun hxI => hx.2 (interior_subset hxI)⟩)
        (hP.isClosed.sdiff isOpen_interior)
  rw [heq]
  exact (hP.inter hQ.frontier).union (hP.closure_sdiff hQ)

def canonicalOddPiece (S'' T'' : ℤ → Set E3) (i : ℤ) : Set E3 :=
  T'' (2 * i + 1) \ (interior (S'' (2 * i)) ∪ interior (S'' (2 * i + 2)))

def towerWindowPiece (S'' T'' : ℤ → Set E3) (i : ℤ) (j : Fin 3) : Set E3 :=
  if j = 0 then T'' (2 * i) else if j = 1 then canonicalOddPiece S'' T'' i
    else T'' (2 * i + 2)

theorem IsCanonicalTower.solid_disjoint
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart)
    {i k : ℤ} (hik : 2 ≤ |i - k|) : Disjoint (d.S'' i) (d.S'' k) :=
  (hapart i k hik).mono (IsCanonicalTower.solid_subset_outer d hconfig i)
    (IsCanonicalTower.solid_subset_outer d hconfig k)

theorem IsCanonicalTower.even_boundary_disjoint_interior
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart)
    (i k : ℤ) : Disjoint (d.T'' (2 * i)) (interior (d.S'' (2 * k))) := by
  by_cases hik : i = k
  · subst k
    rw [IsCanonicalTower.boundary_eq d hconfig]
    exact disjoint_interior_frontier.symm
  · exact (IsCanonicalTower.solid_disjoint d hconfig hapart
      (by rw [le_abs]; omega)).mono
      (IsCanonicalTower.boundary_subset_solid d hconfig _) interior_subset

theorem IsCanonicalTower.oddPiece_isPolyhedron
    (d : CanonicalTowerData) (hconfig : d.config) (i : ℤ) :
    IsPolyhedron (canonicalOddPiece d.S'' d.T'' i) := by
  have hTpoly : ∀ n : ℤ, IsPolyhedron (d.T'' n) := fun n => by
    rw [IsCanonicalTower.boundary_eq d hconfig n]
    exact (IsCanonicalTower.solid_isPolyhedron d hconfig n).frontier
  rw [canonicalOddPiece, ← sdiff_sdiff]
  exact polyhedron_sdiff_interior
    (polyhedron_sdiff_interior (hTpoly _) (IsCanonicalTower.solid_isPolyhedron d hconfig _))
    (IsCanonicalTower.solid_isPolyhedron d hconfig _)

theorem IsCanonicalTower.oddPiece_eq_sdiff_iUnion
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) (i : ℤ) :
    canonicalOddPiece d.S'' d.T'' i =
      d.T'' (2 * i + 1) \ ⋃ k, interior (d.S'' (2 * k)) := by
  have hboundary_subset_outer : ∀ n : ℤ, d.T'' n ⊆ d.φ '' d.S n := fun n =>
    (IsCanonicalTower.boundary_subset_solid d hconfig n).trans
      (IsCanonicalTower.solid_subset_outer d hconfig n)
  ext x
  constructor
  · rintro ⟨hxT, hxI⟩
    refine ⟨hxT, ?_⟩
    intro hxU
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    by_cases hki : k = i
    · exact hxI (Or.inl (hki ▸ hxk))
    by_cases hkn : k = i + 1
    · apply hxI
      right
      simpa [hkn, mul_add] using hxk
    · exact disjoint_left.mp (hapart (2 * i + 1) (2 * k) (by rw [le_abs]; omega))
        (hboundary_subset_outer _ hxT)
        (IsCanonicalTower.solid_subset_outer d hconfig _ (interior_subset hxk))
  · rintro ⟨hxT, hxU⟩
    refine ⟨hxT, ?_⟩
    rintro (hx | hx)
    · exact hxU (mem_iUnion.mpr ⟨i, hx⟩)
    · apply hxU
      refine mem_iUnion.mpr ⟨i + 1, ?_⟩
      simpa [mul_add] using hx

theorem IsCanonicalTower.initialSurface_eq_iUnion
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) :
    initialSurface d.S'' d.T'' d.P' =
      (⋃ i, d.T'' (2 * i) ∪ canonicalOddPiece d.S'' d.T'' i) ∪ {d.P'} := by
  simp only [initialSurface, IsCanonicalTower.oddPiece_eq_sdiff_iUnion d hconfig hapart,
    iUnion_union_distrib, iUnion_sdiff]

theorem IsCanonicalTower.oddPiece_inter_even
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart)
    (i k : ℤ) :
    canonicalOddPiece d.S'' d.T'' i ∩ d.T'' (2 * k) =
      d.T'' (2 * i + 1) ∩ d.T'' (2 * k) := by
  rw [IsCanonicalTower.oddPiece_eq_sdiff_iUnion d hconfig hapart]
  refine Subset.antisymm (fun _ hx => ⟨hx.1.1, hx.2⟩) ?_
  rintro x ⟨hxT, hxE⟩
  refine ⟨⟨hxT, ?_⟩, hxE⟩
  intro hxU
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
  exact disjoint_left.mp
    (IsCanonicalTower.even_boundary_disjoint_interior d hconfig hapart k j) hxE hxj

theorem IsCanonicalTower.finite_oddPiece_traceCircles_lower
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) (i : ℤ) :
    (traceCircles (canonicalOddPiece d.S'' d.T'' i) (d.T'' (2 * i))).Finite := by
  have heq : traceCircles (canonicalOddPiece d.S'' d.T'' i) (d.T'' (2 * i)) =
      traceCircles (d.T'' (2 * i)) (d.T'' (2 * i + 1)) := by
    simp only [traceCircles, IsCanonicalTower.oddPiece_inter_even d hconfig hapart, inter_comm]
  rw [heq]
  exact IsCanonicalTower.finite_traceCircles d hconfig _

theorem IsCanonicalTower.finite_oddPiece_traceCircles_upper
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) (i : ℤ) :
    (traceCircles (canonicalOddPiece d.S'' d.T'' i) (d.T'' (2 * (i + 1)))).Finite := by
  have heq : traceCircles (canonicalOddPiece d.S'' d.T'' i) (d.T'' (2 * (i + 1))) =
      traceCircles (d.T'' (2 * i + 1)) (d.T'' (2 * i + 1 + 1)) := by
    unfold traceCircles
    rw [IsCanonicalTower.oddPiece_inter_even d hconfig hapart i (i + 1)]
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
  rw [heq]
  exact IsCanonicalTower.finite_traceCircles d hconfig _

theorem IsCanonicalTower.windowPiece_isPolyhedron
    (d : CanonicalTowerData) (hconfig : d.config)
    (i : ℤ) (j : Fin 3) : IsPolyhedron (towerWindowPiece d.S'' d.T'' i j) := by
  have hTpoly : ∀ n : ℤ, IsPolyhedron (d.T'' n) := fun n => by
    rw [IsCanonicalTower.boundary_eq d hconfig n]
    exact (IsCanonicalTower.solid_isPolyhedron d hconfig n).frontier
  unfold towerWindowPiece
  split
  · exact hTpoly _
  · split
    · exact IsCanonicalTower.oddPiece_isPolyhedron d hconfig _
    · exact hTpoly _

theorem IsCanonicalTower.exists_surface_window_triangulation
    (d : CanonicalTowerData) (hconfig : d.config)
    (window : Finset ℤ) :
    ∃ K : Geometry.SimplicialComplex ℝ E3, K.faces.Finite ∧
      K.space = ⋃ i ∈ window, ⋃ j : Fin 3, towerWindowPiece d.S'' d.T'' i j ∧
      ∀ i ∈ window, ∀ j : Fin 3,
        towerWindowPiece d.S'' d.T'' i j =
          ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E3) ⊆ towerWindowPiece d.S'' d.T'' i j},
            convexHull ℝ (s : Set E3) := by
  classical
  let Q : window × Fin 3 → Set E3 := fun p => towerWindowPiece d.S'' d.T'' p.1 p.2
  have hQ : ∀ p, IsPolyhedron (Q p) :=
    fun p => IsCanonicalTower.windowPiece_isPolyhedron d hconfig p.1 p.2
  obtain ⟨K, hKfin, hK⟩ := (IsPolyhedron.iUnion hQ).exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨R, hRK, hRfin, hcover⟩ := exists_isSubdivision_subcomplexes K Q hQ
    (fun p => (subset_iUnion Q p).trans hK.ge)
  refine ⟨R, hRfin, ?_, fun i hi j => hcover (⟨i, hi⟩, j)⟩
  rw [hRK.space_eq, hK]
  ext x
  simp only [Q, mem_iUnion, Prod.exists, Subtype.exists]

theorem IsCanonicalTower.exists_finite_carrier_neighborhood
    (d : CanonicalTowerData) (hlocallyFinite : d.locallyFinite)
    {C : Set E3} (hC : IsCompact C) (hCI : C ⊆ d.I \ {d.P'}) :
    ∃ (U : Set E3) (window : Finset ℤ), IsOpen U ∧ C ⊆ U ∧
      ∀ i : ℤ, (d.φ '' d.S i ∩ U).Nonempty → i ∈ window := by
  classical
  have hlocal : ∀ x ∈ C, ∃ U ∈ 𝓝 x, {i | (d.φ '' d.S i ∩ U).Nonempty}.Finite := by
    intro x hx
    exact hlocallyFinite x (hCI hx).1 (hCI hx).2
  obtain ⟨U, hU, hCU, hfin⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_superset_finite_inter_of_isCompact hlocal hC
  exact ⟨U, hfin.toFinset, hU, hCU, fun i hi => hfin.mem_toFinset.mpr hi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
