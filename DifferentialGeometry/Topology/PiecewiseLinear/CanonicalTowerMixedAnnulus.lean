/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerEssentialSeams
public import DifferentialGeometry.Topology.PiecewiseLinear.PLAnnulusReversal
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSeamDeletion
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusMixedAnnulus

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def oddTorusSeams (T'' : ℤ → Set E3) (i : ℤ) : Set (Set E3) :=
  traceCircles (T'' (2 * i)) (T'' (2 * i + 1)) ∪
    traceCircles (T'' (2 * i + 1)) (T'' (2 * (i + 1)))

theorem IsCanonicalTower.finite_oddTorusSeams
    (d : CanonicalTowerData) (hconfig : d.config) (i : ℤ) :
    (oddTorusSeams d.T'' i).Finite := by
  apply (IsCanonicalTower.finite_traceCircles d hconfig (2 * i)).union
  simpa only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using
    IsCanonicalTower.finite_traceCircles d hconfig (2 * i + 1)

theorem IsCanonicalTower.oddTorusSeams_pairwiseDisjoint
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) (i : ℤ) :
    (oddTorusSeams d.T'' i).PairwiseDisjoint id := by
  have hTdis : Disjoint (d.T'' (2 * i)) (d.T'' (2 * (i + 1))) :=
    (hapart (2 * i) (2 * (i + 1)) (by rw [le_abs]; omega)).mono
      ((IsCanonicalTower.boundary_subset_solid d hconfig _).trans
        (IsCanonicalTower.solid_subset_outer d hconfig _))
      ((IsCanonicalTower.boundary_subset_solid d hconfig _).trans
        (IsCanonicalTower.solid_subset_outer d hconfig _))
  intro G hG H hH hGH
  rcases hG with hG | hG <;> rcases hH with hH | hH
  · exact pairwiseDisjoint_traceCircles _ _ hG hH hGH
  · exact hTdis.mono ((traceCircles_subset hG).trans inter_subset_left)
      ((traceCircles_subset hH).trans inter_subset_right)
  · exact hTdis.symm.mono ((traceCircles_subset hG).trans inter_subset_right)
      ((traceCircles_subset hH).trans inter_subset_left)
  · exact pairwiseDisjoint_traceCircles _ _ hG hH hGH

theorem IsCanonicalTower.exists_mixed_oddPiece_annulus
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) (i : ℤ) :
    ∃ Glo Ghi B : Set E3,
      Glo ∈ traceCircles (canonicalOddPiece d.S'' d.T'' i) (d.T'' (2 * i)) ∧
      Ghi ∈ traceCircles (canonicalOddPiece d.S'' d.T'' i) (d.T'' (2 * (i + 1))) ∧
      ¬ boundsDiskIn Glo (d.T'' (2 * i + 1)) ∧
      ¬ boundsDiskIn Ghi (d.T'' (2 * i + 1)) ∧
      IsPLAnnulusWithEnds B Glo Ghi ∧ B ⊆ d.T'' (2 * i + 1) ∧
      Disjoint (B \ (Glo ∪ Ghi))
        (⋃ G ∈ {G ∈ oddTorusSeams d.T'' i | ¬ boundsDiskIn G (d.T'' (2 * i + 1))}, G) ∧
      IsClosed (d.T'' (2 * i + 1) \ (B \ (Glo ∪ Ghi))) ∧
      closure (B \ (Glo ∪ Ghi)) = B ∧
      ∀ x ∈ B \ (Glo ∪ Ghi), connectedComponentIn
        (d.T'' (2 * i + 1) \
          ⋃ G ∈ {G ∈ oddTorusSeams d.T'' i | ¬ boundsDiskIn G (d.T'' (2 * i + 1))}, G) x =
        B \ (Glo ∪ Ghi) := by
  classical
  let L := traceCircles (d.T'' (2 * i)) (d.T'' (2 * i + 1))
  let H := traceCircles (d.T'' (2 * i + 1)) (d.T'' (2 * (i + 1)))
  let Γ := {G ∈ oddTorusSeams d.T'' i | ¬ boundsDiskIn G (d.T'' (2 * i + 1))}
  have hΓfin : Γ.Finite :=
    (IsCanonicalTower.finite_oddTorusSeams d hconfig i).subset fun _ hG => hG.1
  let _ := hΓfin.to_subtype
  have hΓsphere : ∀ G : Γ, IsPLSphere 1 (G : Set E3) := by
    intro G
    rcases G.property.1 with hG | hG
    · exact traceCircles_isPLSphere hG
    · exact traceCircles_isPLSphere hG
  have hΓsub : ∀ G : Γ, (G : Set E3) ⊆ d.T'' (2 * i + 1) := by
    intro G
    rcases G.property.1 with hG | hG
    · exact (traceCircles_subset hG).trans inter_subset_right
    · exact (traceCircles_subset hG).trans inter_subset_left
  have hΓdis : Pairwise fun G H : Γ => Disjoint (G : Set E3) (H : Set E3) := by
    intro G H hne
    exact IsCanonicalTower.oddTorusSeams_pairwiseDisjoint d hconfig hapart i
      G.property.1 H.property.1 (fun heq => hne (Subtype.ext heq))
  have hboundary_outer : ∀ n : ℤ, d.T'' n ⊆ d.φ '' d.S n := fun n =>
    (IsCanonicalTower.boundary_subset_solid d hconfig n).trans
      (IsCanonicalTower.solid_subset_outer d hconfig n)
  have hLH : Disjoint L H := by
    apply disjoint_left.mpr
    intro G hL hH
    obtain ⟨x, hx⟩ := (traceCircles_isPLSphere hL).nonempty
    have hlow := (traceCircles_subset hL hx).1
    have hhigh := (traceCircles_subset hH hx).2
    exact disjoint_left.mp
      (hapart (2 * i) (2 * (i + 1)) (by rw [le_abs]; omega))
      (hboundary_outer _ hlow) (hboundary_outer _ hhigh)
  obtain ⟨Glo, Ghi, hlo, hhi, hloe, hhie, -, -, -⟩ :=
    IsCanonicalTower.exists_essential_oddPiece_seams d hconfig hapart i
  have hlo' : Glo ∈ L := by
    simpa only [L, traceCircles, IsCanonicalTower.oddPiece_inter_even d hconfig hapart,
      inter_comm] using hlo
  have hhi' : Ghi ∈ H := by
    simpa only [H, traceCircles, IsCanonicalTower.oddPiece_inter_even d hconfig hapart] using hhi
  let lo : Γ := ⟨Glo, Or.inl hlo', hloe⟩
  let hi : Γ := ⟨Ghi, Or.inr hhi', hhie⟩
  let color : Γ → Bool := fun G => decide ((G : Set E3) ∈ L)
  have hcolors : color lo ≠ color hi := by
    have hhinL : Ghi ∉ L := fun h => disjoint_left.mp hLH h hhi'
    simp only [color, lo, hi, hlo', hhinL, decide_true, decide_false, ne_eq,
      Bool.true_eq_false, not_false_eq_true]
  have hsolid : IsCombinatorialSolidTorus (d.S'' (2 * i + 1)) := by
    simpa using (hconfig (2 * i + 1)).isPolyhedralSolidTorus 0
  obtain ⟨a, b, B, hab, hB, hBT, hBdis, hBclosed, hBcl, hBcomp⟩ :=
    hsolid.exists_annulus_between_essential_circles_of_ne_colors
      (fun G : Γ => (G : Set E3)) hΓsphere
      (fun G => by rw [← IsCanonicalTower.boundary_eq d hconfig]; exact hΓsub G) hΓdis
      (fun G => by rw [← IsCanonicalTower.boundary_eq d hconfig]; exact G.property.2)
      color hcolors
  have hunion : (⋃ G : Γ, (G : Set E3)) = ⋃ G ∈ Γ, G := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
  rw [hunion] at hBdis hBcomp
  rw [← IsCanonicalTower.boundary_eq d hconfig] at hBT hBclosed hBcomp
  have hreverse : ∀ G ∈ L, G ∈ traceCircles (canonicalOddPiece d.S'' d.T'' i) (d.T'' (2 * i)) :=
    fun G hG => by
      simpa only [L, traceCircles, IsCanonicalTower.oddPiece_inter_even d hconfig hapart,
        inter_comm] using hG
  have hforward : ∀ G ∈ H, G ∈ traceCircles (canonicalOddPiece d.S'' d.T'' i)
      (d.T'' (2 * (i + 1))) := fun G hG => by
    simpa only [H, traceCircles, IsCanonicalTower.oddPiece_inter_even d hconfig hapart] using hG
  by_cases haL : (a : Set E3) ∈ L
  · have hbnL : (b : Set E3) ∉ L := by
      intro hbL
      exact hab (by simp only [color, haL, hbL])
    have hbH : (b : Set E3) ∈ H := b.property.1.resolve_left hbnL
    exact ⟨a, b, B, hreverse a haL, hforward b hbH, a.property.2, b.property.2,
      hB, hBT, hBdis, hBclosed, hBcl, hBcomp⟩
  · have hbL : (b : Set E3) ∈ L := by
      by_contra hbnL
      exact hab (by simp only [color, haL, hbnL])
    have haH : (a : Set E3) ∈ H := a.property.1.resolve_left haL
    refine ⟨b, a, B, hreverse b hbL, hforward a haH, b.property.2, a.property.2,
      hB.symm, hBT, ?_, ?_, ?_, ?_⟩
    · simpa only [union_comm] using hBdis
    · simpa only [union_comm] using hBclosed
    · simpa only [union_comm] using hBcl
    · simpa only [union_comm] using hBcomp

end DifferentialGeometry.Topology.PiecewiseLinear
