/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.PseudoCell
public import DifferentialGeometry.Topology.PiecewiseLinear.TraceCircles

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def traceCircles (L T : Set E3) : Set (Set E3) :=
  {G | ∃ x ∈ L ∩ T, G = connectedComponentIn (L ∩ T) x ∧ IsPLSphere 1 G}

def boundsDiskIn (G T : Set E3) : Prop :=
  ∃ (Δ : Set E3) (r : (Fin 3 → ℝ) → E3),
    IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ T ∧
      G = r '' stdSimplexBoundary 2

noncomputable def nullTraceCount (L T : Set E3) : ℕ :=
  {G ∈ traceCircles L T | boundsDiskIn G T}.ncard

theorem traceCircles_eq_range_of_finite_circle_union {L T : Set E3} {ι : Type*} [Finite ι]
    {G : ι → Set E3} (hG : ∀ i, IsPLSphere 1 (G i))
    (hdis : Pairwise fun i j => Disjoint (G i) (G j)) (hcover : L ∩ T = ⋃ i, G i) :
    traceCircles L T = range G := by
  change TraceCircles.traceCircles L T = range G
  exact TraceCircles.traceCircles_eq_range_of_finite_circle_union hG hdis hcover

theorem traceCircles_subset {L T G : Set E3} (hG : G ∈ traceCircles L T) : G ⊆ L ∩ T := by
  obtain ⟨x, -, rfl, -⟩ := hG
  exact connectedComponentIn_subset _ _

theorem traceCircles_isPLSphere {L T G : Set E3} (hG : G ∈ traceCircles L T) :
    IsPLSphere 1 G := hG.choose_spec.2.2

theorem nullTraceCount_le {L T : Set E3} (hfin : (traceCircles L T).Finite) :
    nullTraceCount L T ≤ (traceCircles L T).ncard :=
  Set.ncard_le_ncard (fun _ h => h.1) hfin

theorem nullTraceCount_eq_zero_iff {L T : Set E3} (hfin : (traceCircles L T).Finite) :
    nullTraceCount L T = 0 ↔ ∀ G ∈ traceCircles L T, ¬ boundsDiskIn G T := by
  rw [nullTraceCount, Set.ncard_eq_zero (hfin.subset fun _ h => by exact h.1)]
  simp only [Set.eq_empty_iff_forall_notMem, mem_ofPred_eq, not_and]

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.solid_isPolyhedron
    (d : CanonicalTowerData) (hconfig : d.config) (i : ℤ) :
    IsPolyhedron (d.S'' i) := by
  have hi : IsCombinatorialSolidTorus (d.S'' i) := by
    simpa using (hconfig i).isPolyhedralSolidTorus 0
  exact hi.isPolyhedron

theorem IsCanonicalTower.boundary_eq
    (d : CanonicalTowerData) (hconfig : d.config) (i : ℤ) :
    d.T'' i = frontier (d.S'' i) := by
  simpa using (hconfig i).boundaryEq 0

theorem IsCanonicalTower.boundary_isPolyhedron
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    IsPolyhedron (T'' i) := by
  let d : CanonicalTowerData :=
    { φ := φ, Pt := Pt, Dp := Dp, Dpint := Dpint, J := J, A := A, S := S, T := T,
      S'' := S'', T'' := T'', Dimg := Dimg, Dbdimg := Dbdimg, W := W, I := I, P' := P' }
  have hconfig : d.config := htw.config
  change IsPolyhedron (d.T'' i)
  rw [IsCanonicalTower.boundary_eq d hconfig i]
  exact (IsCanonicalTower.solid_isPolyhedron d hconfig i).frontier

theorem IsCanonicalTower.boundary_subset_solid
    (d : CanonicalTowerData) (hconfig : d.config) (i : ℤ) :
    d.T'' i ⊆ d.S'' i := by
  rw [IsCanonicalTower.boundary_eq d hconfig i]
  exact (IsCanonicalTower.solid_isPolyhedron d hconfig i).isClosed.frontier_subset

theorem IsCanonicalTower.solid_subset_outer
    (d : CanonicalTowerData) (hconfig : d.config) (i : ℤ) :
    d.S'' i ⊆ d.φ '' d.S i := by
  have hi : d.S'' i ⊆ interior (d.φ '' d.S i) := by
    simpa using (hconfig i).innerSubset 0
  exact hi.trans interior_subset

theorem IsCanonicalTower.boundary_subset_outer
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    T'' i ⊆ φ '' S i := by
  let d : CanonicalTowerData :=
    { φ := φ, Pt := Pt, Dp := Dp, Dpint := Dpint, J := J, A := A, S := S, T := T,
      S'' := S'', T'' := T'', Dimg := Dimg, Dbdimg := Dbdimg, W := W, I := I, P' := P' }
  have hconfig : d.config := htw.config
  change d.T'' i ⊆ d.φ '' d.S i
  exact (IsCanonicalTower.boundary_subset_solid d hconfig i).trans
    (IsCanonicalTower.solid_subset_outer d hconfig i)

theorem IsCanonicalTower.finite_traceCircles
    (d : CanonicalTowerData) (hconfig : d.config) (i : ℤ) :
    (traceCircles (d.T'' i) (d.T'' (i + 1))).Finite := by
  obtain ⟨ι, hι, G, hG, hdis, hcover⟩ := (hconfig i).polygons 0
  have : Finite ι := hι
  have heq : d.T'' i ∩ d.T'' (i + 1) = ⋃ j, G j := by simpa using hcover
  change (TraceCircles.traceCircles (d.T'' i) (d.T'' (i + 1))).Finite
  rw [TraceCircles.traceCircles_eq_range_of_finite_circle_union hG hdis heq]
  exact Set.finite_range G

theorem IsCanonicalTower.traceCircles_cover
    (d : CanonicalTowerData) (hconfig : d.config) (i : ℤ) :
    d.T'' i ∩ d.T'' (i + 1) = ⋃ G ∈ traceCircles (d.T'' i) (d.T'' (i + 1)), G := by
  obtain ⟨ι, hι, G, hG, hdis, hcover⟩ := (hconfig i).polygons 0
  have : Finite ι := hι
  have heq : d.T'' i ∩ d.T'' (i + 1) = ⋃ j, G j := by simpa using hcover
  change d.T'' i ∩ d.T'' (i + 1) =
    ⋃ G ∈ TraceCircles.traceCircles (d.T'' i) (d.T'' (i + 1)), G
  rw [TraceCircles.traceCircles_eq_range_of_finite_circle_union hG hdis heq]
  simpa using heq

theorem IsCanonicalTower.finite_labelled_seams
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (window : Finset ℤ) :
    {p : ℤ × Set E3 | p.1 ∈ window ∧ p.2 ∈ traceCircles (T'' p.1) (T'' (p.1 + 1))}.Finite := by
  let d : CanonicalTowerData :=
    { φ := φ, Pt := Pt, Dp := Dp, Dpint := Dpint, J := J, A := A, S := S, T := T,
      S'' := S'', T'' := T'', Dimg := Dimg, Dbdimg := Dbdimg, W := W, I := I, P' := P' }
  have hconfig : d.config := htw.config
  change {p : ℤ × Set E3 |
    p.1 ∈ window ∧ p.2 ∈ traceCircles (d.T'' p.1) (d.T'' (p.1 + 1))}.Finite
  refine (window.finite_toSet.biUnion fun i _ =>
    (IsCanonicalTower.finite_traceCircles d hconfig i).image (fun G => (i, G))).subset ?_
  rintro ⟨i, G⟩ ⟨hi, hG⟩
  exact mem_biUnion hi ⟨G, hG, rfl⟩

theorem IsCanonicalTower.seam_generator_or_bounds_disks
    (d : CanonicalTowerData) (hconfig : d.config)
    (h314 : plSphereOnCommonBoundarySurjectiveOrBoundsDisk) (i : ℤ) {G : Set E3}
    (hG : G ∈ traceCircles (d.T'' i) (d.T'' (i + 1))) :
    (∀ k ∈ ({i, i + 1} : Set ℤ), ∀ hsub : G ⊆ d.S'' k, ∀ x : G,
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, d.S'' k)) x)) ∨
      (boundsDiskIn G (d.T'' i) ∧ boundsDiskIn G (d.T'' (i + 1))) := by
  have hpoly := traceCircles_isPLSphere hG
  have hsub : G ⊆ d.T'' i ∩ d.T'' (i + 1) := traceCircles_subset hG
  have hd := h314 _ _ _ _ _ _ _ _ _ _ _ (hconfig i) 0 G hpoly (by simpa using hsub)
  rcases hd with hgen | hdisk
  · left
    intro k hk hGS x
    rcases hk with rfl | rfl
    · let gen (Y : Set E3) : Prop := ∀ hsub : G ⊆ Y, ∀ y : G,
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, Y)) y)
      have hg : gen (d.S'' (k + 0)) := hgen 0 (Or.inl rfl)
      rw [add_zero] at hg
      exact hg hGS x
    · simpa using hgen 1 (Or.inr rfl) (by simpa using hGS) x
  · right
    constructor
    · simpa [boundsDiskIn] using hdisk 0 (Or.inl rfl)
    · simpa [boundsDiskIn] using hdisk 1 (Or.inr rfl)

end DifferentialGeometry.Topology.PiecewiseLinear
