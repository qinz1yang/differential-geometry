/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerFiniteWindow
public import DifferentialGeometry.Topology.PiecewiseLinear.FiniteCollaredTrace
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSeamDiskPair

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.boundary_isPLTorus
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    IsPLTorus (T'' i) := by
  let dtw : CanonicalTowerData :=
    { φ := φ, Pt := Pt, Dp := Dp, Dpint := Dpint, J := J, A := A, S := S, T := T,
      S'' := S'', T'' := T'', Dimg := Dimg, Dbdimg := Dbdimg, W := W, I := I, P' := P' }
  have hconfig : dtw.config := htw.config
  have hbe : ∀ n : ℤ, T'' n = frontier (S'' n) :=
    fun n => IsCanonicalTower.boundary_eq dtw hconfig n
  have hX : IsCombinatorialSolidTorus (S'' i) := by
    simpa using (htw.config i).isPolyhedralSolidTorus 0
  rw [hbe]
  exact hX.isPLTorus_frontier

theorem IsCanonicalTower.hasFiniteCollaredTrace_oddPiece
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i j : ℤ) (hj : j = i - 1 ∨ j = i) :
    HasFiniteCollaredTrace (canonicalOddPiece S'' T'' j) (T'' (2 * i)) := by
  let dtw : CanonicalTowerData :=
    { φ := φ, Pt := Pt, Dp := Dp, Dpint := Dpint, J := J, A := A, S := S, T := T,
      S'' := S'', T'' := T'', Dimg := Dimg, Dbdimg := Dbdimg, W := W, I := I, P' := P' }
  have hconfig : dtw.config := htw.config
  have hbe : ∀ n : ℤ, T'' n = frontier (S'' n) :=
    fun n => IsCanonicalTower.boundary_eq dtw hconfig n
  have hbs : ∀ n : ℤ, T'' n ⊆ S'' n :=
    fun n => IsCanonicalTower.boundary_subset_solid dtw hconfig n
  have hso : ∀ n : ℤ, S'' n ⊆ φ '' S n :=
    fun n => IsCanonicalTower.solid_subset_outer dtw hconfig n
  have hcov : ∀ n : ℤ, T'' n ∩ T'' (n + 1) = ⋃ G ∈ traceCircles (T'' n) (T'' (n + 1)), G :=
    fun n => IsCanonicalTower.traceCircles_cover dtw hconfig n
  have hoie : ∀ i k : ℤ, canonicalOddPiece S'' T'' i ∩ T'' (2 * k) = T'' (2 * i + 1) ∩ T'' (2 * k) :=
    fun i k => IsCanonicalTower.oddPiece_inter_even dtw hconfig htw.apart i k
  have hoss : ∀ i : ℤ, canonicalOddPiece S'' T'' i = T'' (2 * i + 1) \ ⋃ k, interior (S'' (2 * k)) :=
    fun i => IsCanonicalTower.oddPiece_eq_sdiff_iUnion dtw hconfig htw.apart i
  have hopoly : ∀ i : ℤ, IsPolyhedron (canonicalOddPiece S'' T'' i) :=
    fun i => IsCanonicalTower.oddPiece_isPolyhedron dtw hconfig i
  have hfl : ∀ i : ℤ, (traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * i))).Finite :=
    fun i => IsCanonicalTower.finite_oddPiece_traceCircles_lower dtw hconfig htw.apart i
  have hfu : ∀ i : ℤ, (traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * (i + 1)))).Finite :=
    fun i => IsCanonicalTower.finite_oddPiece_traceCircles_upper dtw hconfig htw.apart i
  have hfin : (traceCircles (canonicalOddPiece S'' T'' j) (T'' (2 * i))).Finite := by
    rcases hj with hj | hj
    · rw [hj]
      simpa only [sub_add_cancel] using hfu (i - 1)
    · rw [hj]
      exact hfl i
  have hcover : canonicalOddPiece S'' T'' j ∩ T'' (2 * i) =
      ⋃ G ∈ traceCircles (canonicalOddPiece S'' T'' j) (T'' (2 * i)), G := by
    simp only [traceCircles, hoie]
    rcases hj with hj | hj
    · rw [hj, show 2 * (i - 1) + 1 = 2 * i - 1 by omega]
      simpa only [traceCircles, sub_add_cancel] using hcov (2 * i - 1)
    · rw [hj]
      simpa only [traceCircles, inter_comm] using hcov (2 * i)
  refine ⟨hopoly j, hfin, hcover, ?_⟩
  intro G hG
  have hG' : G ∈ traceCircles (T'' (2 * j + 1)) (T'' (2 * i)) := by
    simpa only [traceCircles, hoie] using hG
  have hX : IsCombinatorialSolidTorus (S'' (2 * i)) := by
    simpa using (htw.config (2 * i)).isPolyhedralSolidTorus 0
  have hcross : ∀ x ∈ G,
      HasPLCrossingAt (T'' (2 * j + 1)) (frontier (S'' (2 * i))) x := by
    intro x hx
    obtain ⟨hxO, hxE⟩ := traceCircles_subset hG' hx
    rw [← hbe]
    rcases hj with hj | hj
    · have hi : 2 * j + 1 = 2 * i - 1 := by omega
      rw [hi] at hxO ⊢
      simpa using (htw.config (2 * i - 1)).crossing 0 x
        (by simpa using (show x ∈ T'' (2 * i - 1) ∩ T'' (2 * i) from ⟨hxO, hxE⟩))
    · subst j
      have h : HasPLCrossingAt (T'' (2 * i)) (T'' (2 * i + 1)) x := by
        simpa using (htw.config (2 * i)).crossing 0 x
          (by simpa using (show x ∈ T'' (2 * i) ∩ T'' (2 * i + 1) from ⟨hxE, hxO⟩))
      exact h.symm
  have hcollar := (htw.boundary_isPLTorus (2 * j + 1)).hasPLCircleCollar_sdiff_interior
    hX.isPolyhedron.isClosed hX.subset_closure_interior
    (by simpa only [traceCircles, hoie, ← hbe] using hfin)
    (by simpa only [traceCircles, hoie, ← hbe] using hcover)
    (by simpa only [← hbe] using hG') hcross
  let U := interior (φ '' S (2 * i))
  have hTU : T'' (2 * i) ⊆ U := by
    have hXU : S'' (2 * i) ⊆ U := by
      simpa [U] using (htw.config (2 * i)).innerSubset 0
    exact (hbs _).trans hXU
  have heven : ∀ x ∈ U, ∀ k : ℤ, x ∈ S'' (2 * k) → k = i := by
    intro x hxU k hxk
    by_contra hki
    exact disjoint_left.mp (htw.apart (2 * i) (2 * k) (by rw [le_abs]; omega))
      (interior_subset hxU) (hso _ hxk)
  apply hcollar.of_locally_eq isOpen_interior
    (fun x hx => hTU (traceCircles_subset hG' hx).2)
  rw [hoss]
  ext x
  constructor
  · rintro ⟨⟨hxT, hxAll⟩, hxU⟩
    exact ⟨⟨hxT, fun hxi => hxAll (mem_iUnion.mpr ⟨i, hxi⟩)⟩, hxU⟩
  · rintro ⟨⟨hxT, hxi⟩, hxU⟩
    refine ⟨⟨hxT, ?_⟩, hxU⟩
    intro hxAll
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxAll
    exact hxi (heven x hxU k (interior_subset hxk) ▸ hxk)

end DifferentialGeometry.Topology.PiecewiseLinear
