/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalTowerFiniteWindow
public import DifferentialGeometry.Topology.PiecewiseLinear.IsSpineRevolutionOfOfMemCellInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonCarrierOfSpine
public import DifferentialGeometry.Topology.PiecewiseLinear.OuterTorusTransport

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCanonicalConfiguration.isSpine_image_solid
    {P : Fin 4 → E3} {D Dint : Fin 3 → Set E3} {J : Fin 4 → Set E3}
    {A S T : Fin 3 → Set E3} {N : Set E3} {φ : E3 → E3}
    {S'' T'' : Fin 3 → Set E3}
    (hc : IsCanonicalConfiguration P D Dint J A S T N φ S'' T'')
    (j : Fin 3) (k : Fin 4) (hk : k = j.castSucc ∨ k = j.succ) :
    IsSpine (φ '' S j) (φ '' J k) := by
  have hSN : S j ⊆ N := hc.unionEq.symm ▸ subset_iUnion S j
  have hp : P k ∈ Dint j := by
    rcases hk with rfl | rfl
    · exact hc.base.chain.segmentSubset j (left_mem_segment ℝ _ _)
    · exact hc.base.chain.segmentSubset j (right_mem_segment ℝ _ _)
  have hsp : IsSpine (S j) (J k) := by
    rw [hc.base.solidEq j, hc.base.circleEq k]
    exact isSpine_revolutionOf_of_mem_cellInterior (hc.base.chain.cell j)
      (hc.base.chain.halfPlane j) hp
  exact hsp.image_of_isEmbedding (hc.isEmbedding.comp (IsEmbedding.inclusion hSN))

theorem IsCanonicalTower.isSpine_outer
    (d : CanonicalTowerData) (hconfig : d.config)
    (i k : ℤ) (hk : k = i ∨ k = i + 1) :
    IsSpine (d.φ '' d.S i) (d.φ '' d.J k) := by
  rcases hk with hk | hk
  · subst k
    simpa using (hconfig i).isSpine_image_solid 0 0 (Or.inl rfl)
  · subst k
    simpa using (hconfig i).isSpine_image_solid 0 1 (Or.inr rfl)

theorem IsCanonicalTower.circle_subset_interior
    (d : CanonicalTowerData) (hconfig : d.config)
    (i k : ℤ) (hk : k = i ∨ k = i + 1) : d.φ '' d.J k ⊆ interior (d.S'' i) := by
  have h := hconfig i
  rcases hk with rfl | rfl
  · simpa using (image_mono (h.base.circle_subset_annulus 0 0 (Or.inl rfl))).trans
      (h.annulusImageSubset 0)
  · simpa using (image_mono (h.base.circle_subset_annulus 0 1 (Or.inr rfl))).trans
      (h.annulusImageSubset 0)

theorem IsCanonicalTower.circle_carriesFundamentalGroupOnto
    (d : CanonicalTowerData) (hconfig : d.config)
    (i k : ℤ) (hk : k = i ∨ k = i + 1) :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (d.φ '' d.J k) (d.S'' i) := by
  have hsolid : IsCombinatorialSolidTorus (d.S'' i) := by
    simpa using (hconfig i).isPolyhedralSolidTorus 0
  have hinner : d.S'' i ⊆ interior (d.φ '' d.S i) := by
    simpa using (hconfig i).innerSubset 0
  have hsp := IsCanonicalTower.isSpine_outer d hconfig i k hk
  exact ⟨(IsCanonicalTower.circle_subset_interior d hconfig i k hk).trans interior_subset,
    fun hsub x =>
    (fundamentalGroup_map_inclusion_bijective_of_isSpine_of_isTopologicalSolidTorus
      hsolid.1 hsp.isTopologicalSolidTorus hinner hsp hsub x).2⟩

theorem IsCanonicalTower.exists_polygon_carrier_lower
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) (i : ℤ) :
    ∃ K : Set E3, IsPLSphere 1 K ∧ K ⊆ d.T'' (i + 1) ∩ interior (d.S'' i) ∧
      DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto K (d.S'' (i + 1)) := by
  have hsolid : ∀ j, IsCombinatorialSolidTorus (d.S'' j) := fun j => by
    simpa using (hconfig j).isPolyhedralSolidTorus 0
  have hinner : ∀ j, d.S'' j ⊆ interior (d.φ '' d.S j) := fun j => by
    simpa using (hconfig j).innerSubset 0
  have hsp₁ := IsCanonicalTower.isSpine_outer d hconfig i (i + 1) (Or.inr rfl)
  have hsp₂ := IsCanonicalTower.isSpine_outer d hconfig (i + 1) (i + 1) (Or.inl rfl)
  have hsp₀ := IsCanonicalTower.isSpine_outer d hconfig i i (Or.inl rfl)
  have hother : d.φ '' d.J i ⊆ d.φ '' d.S (i - 1) :=
    (IsCanonicalTower.circle_subset_interior d hconfig (i - 1) i (Or.inr (by omega))).trans
      (interior_subset.trans (IsCanonicalTower.solid_subset_outer d hconfig (i - 1)))
  have hdis : Disjoint (d.φ '' d.J i) (d.S'' (i + 1)) :=
    (hapart (i - 1) (i + 1) (by rw [le_abs]; omega)).mono hother
      (IsCanonicalTower.solid_subset_outer d hconfig (i + 1))
  obtain ⟨K, hK, hsub, hgen⟩ := exists_polygon_carrier_of_spine
    (hsolid i) (hsolid (i + 1)) hsp₁.isTopologicalSolidTorus
    hsp₂.isTopologicalSolidTorus (hinner i) (hinner (i + 1)) hsp₁ hsp₂
    (IsCanonicalTower.circle_subset_interior d hconfig i (i + 1) (Or.inr rfl))
    (IsCanonicalTower.circle_subset_interior d hconfig (i + 1) (i + 1) (Or.inl rfl))
    hsp₀.nonempty
    (IsCanonicalTower.circle_subset_interior d hconfig i i (Or.inl rfl)) hdis
    (IsCanonicalTower.circle_carriesFundamentalGroupOnto d hconfig i i (Or.inl rfl))
  exact ⟨K, hK, by rwa [IsCanonicalTower.boundary_eq d hconfig], hgen⟩

theorem IsCanonicalTower.exists_polygon_carrier_upper
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) (i : ℤ) :
    ∃ K : Set E3, IsPLSphere 1 K ∧ K ⊆ d.T'' i ∩ interior (d.S'' (i + 1)) ∧
      DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto K (d.S'' i) := by
  have hsolid : ∀ j, IsCombinatorialSolidTorus (d.S'' j) := fun j => by
    simpa using (hconfig j).isPolyhedralSolidTorus 0
  have hinner : ∀ j, d.S'' j ⊆ interior (d.φ '' d.S j) := fun j => by
    simpa using (hconfig j).innerSubset 0
  have hsp₁ := IsCanonicalTower.isSpine_outer d hconfig (i + 1) (i + 1) (Or.inl rfl)
  have hsp₂ := IsCanonicalTower.isSpine_outer d hconfig i (i + 1) (Or.inr rfl)
  have hsp₀ := IsCanonicalTower.isSpine_outer d hconfig (i + 1) (i + 2) (Or.inr (by omega))
  have hother : d.φ '' d.J (i + 2) ⊆ d.φ '' d.S (i + 2) :=
    (IsCanonicalTower.circle_subset_interior d hconfig (i + 2) (i + 2) (Or.inl rfl)).trans
      (interior_subset.trans (IsCanonicalTower.solid_subset_outer d hconfig (i + 2)))
  have hdis : Disjoint (d.φ '' d.J (i + 2)) (d.S'' i) :=
    (hapart (i + 2) i (by rw [le_abs]; omega)).mono hother
      (IsCanonicalTower.solid_subset_outer d hconfig i)
  obtain ⟨K, hK, hsub, hgen⟩ := exists_polygon_carrier_of_spine
    (hsolid (i + 1)) (hsolid i) hsp₁.isTopologicalSolidTorus
    hsp₂.isTopologicalSolidTorus (hinner (i + 1)) (hinner i) hsp₁ hsp₂
    (IsCanonicalTower.circle_subset_interior d hconfig (i + 1) (i + 1) (Or.inl rfl))
    (IsCanonicalTower.circle_subset_interior d hconfig i (i + 1) (Or.inr rfl)) hsp₀.nonempty
    (IsCanonicalTower.circle_subset_interior d hconfig (i + 1) (i + 2) (Or.inr (by omega))) hdis
    (IsCanonicalTower.circle_carriesFundamentalGroupOnto d hconfig (i + 1) (i + 2)
      (Or.inr (by omega)))
  exact ⟨K, hK, by rwa [IsCanonicalTower.boundary_eq d hconfig], hgen⟩

theorem IsCanonicalTower.exists_disjoint_polygon_carriers
    (d : CanonicalTowerData) (hconfig : d.config) (hapart : d.apart) (i : ℤ) :
    ∃ Klo Khi : Set E3, IsPLSphere 1 Klo ∧ IsPLSphere 1 Khi ∧
      Klo ⊆ d.T'' i ∩ interior (d.S'' (i - 1)) ∧
      Khi ⊆ d.T'' i ∩ interior (d.S'' (i + 1)) ∧ Disjoint Klo Khi ∧
      DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto Klo (d.S'' i) ∧
      DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto Khi (d.S'' i) := by
  obtain ⟨Klo, hlo, hlosub, hlogen⟩ :=
    IsCanonicalTower.exists_polygon_carrier_lower d hconfig hapart (i - 1)
  obtain ⟨Khi, hhi, hhisub, hhigen⟩ :=
    IsCanonicalTower.exists_polygon_carrier_upper d hconfig hapart i
  have hlosub' : Klo ⊆ d.T'' i ∩ interior (d.S'' (i - 1)) := by simpa using hlosub
  have hlogen' : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto Klo (d.S'' i) := by simpa using hlogen
  refine ⟨Klo, Khi, hlo, hhi, hlosub', hhisub, ?_, hlogen', hhigen⟩
  exact (IsCanonicalTower.solid_disjoint d hconfig hapart
      (i := i - 1) (k := i + 1) (by rw [le_abs]; omega)).mono
    (hlosub'.trans inter_subset_right |>.trans interior_subset)
    (hhisub.trans inter_subset_right |>.trans interior_subset)

end DifferentialGeometry.Topology.PiecewiseLinear
