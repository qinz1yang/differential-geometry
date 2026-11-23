/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Manifold.EmbeddingLocalHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsAnnularSplitBall
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskPlaneChart
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPairExtension

@[expose] public section

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_halfspace_chart_of_ball_pair
    {P Q D : Set E3} (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q)
    {r : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : P ∩ Q = D) (hDP : D ⊆ frontier P) (hDQ : D ⊆ frontier Q) :
    ∃ e : OpenPartialHomeomorph E3 (Plane × ℝ),
      D \ r '' stdSimplexBoundary 2 ⊆ e.source ∧ e.source ⊆ interior (P ∪ Q) ∧
      (∀ x ∈ e.source, x ∈ P ↔ 0 ≤ (e x).2) ∧
      (∀ x ∈ e.source, x ∈ Q ↔ (e x).2 ≤ 0) ∧
      ∀ x ∈ e.source, x ∈ D ↔ (e x).2 = 0 := by
  obtain ⟨c, hDc, -, -, -, hcfr, hcP⟩ :=
    hP.exists_openPartialHomeomorph_boundary_disk_plane ⟨r, hr⟩ hDP isOpen_univ (subset_univ D)
  let e := c.restr (interior (P ∪ Q))
  have hes : e.source = c.source ∩ interior (P ∪ Q) :=
    c.restr_source' _ isOpen_interior
  have hsource : D \ r '' stdSimplexBoundary 2 ⊆ e.source := by
    intro x hx
    rw [hes]
    exact ⟨hDc hx.1, sdiff_subset_interior_union_of_inter_eq hP hQ hr hmeet hDP hDQ hx⟩
  have hPside (x : E3) (hx : x ∈ e.source) : x ∈ P ↔ 0 ≤ (e x).2 :=
    hcP x ((hes ▸ hx).1)
  have hQside (x : E3) (hx : x ∈ e.source) : x ∈ Q ↔ (e x).2 ≤ 0 := by
    have hx' := hes ▸ hx
    constructor
    · intro hxQ
      by_contra hpos
      have hxP : x ∈ P := (hcP x hx'.1).mpr (le_of_lt (lt_of_not_ge hpos))
      have hz : (e x).2 = 0 := (hcfr x hx'.1).mp (hDP (hmeet ▸ ⟨hxP, hxQ⟩))
      exact hpos (le_of_eq hz)
    · intro hle
      by_cases hxP : x ∈ P
      · have hz : (c x).2 = 0 := le_antisymm hle ((hcP x hx'.1).mp hxP)
        have hxfr := (hcfr x hx'.1).mpr hz
        by_contra hxQ
        apply hxfr.2
        refine interior_maximal (t := interior (P ∪ Q) ∩ Qᶜ) (fun y hy => ?_)
          (isOpen_interior.inter hQ.isPolyhedron.isClosed.isOpen_compl) ⟨hx'.2, hxQ⟩
        exact (interior_subset hy.1).resolve_right hy.2
      · exact (interior_subset hx'.2).resolve_left hxP
  refine ⟨e, hsource, fun _ hx => (hes ▸ hx).2, hPside, hQside, ?_⟩
  intro x hx
  rw [← hmeet, mem_inter_iff, hPside x hx, hQside x hx]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

open Set
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [HasGroupoid M (plGroupoid 3)]

theorem exists_halfspace_chart_of_cell_pair
    {C₁ B₁ C₂ B₂ D J : Set M}
    (h₁ : IsPLCellOn 3 C₁ B₁) (h₂ : IsPLCellOn 3 C₂ B₂)
    (hD : IsPLCellOn 2 D J) (hmeet : C₁ ∩ C₂ = D)
    (hD₁ : D ⊆ B₁) (hD₂ : D ⊆ B₂) :
    ∃ e : OpenPartialHomeomorph M (Plane × ℝ),
      D \ J ⊆ e.source ∧ e.source ⊆ interior (C₁ ∪ C₂) ∧
      (∀ x ∈ e.source, x ∈ C₁ ↔ 0 ≤ (e x).2) ∧
      (∀ x ∈ e.source, x ∈ C₂ ↔ (e x).2 ≤ 0) ∧
      ∀ x ∈ e.source, x ∈ D ↔ (e x).2 = 0 := by
  obtain ⟨P, Q, hP, hQ, -, hI, hIP, hIQ, F, hF, hFP, hFQ, hFD⟩ :=
    exists_isPLHomeomorphInto_ball_pair_of_cell_pair h₁ h₂ hD hmeet hD₁ hD₂
  obtain ⟨r, hr⟩ := id hI
  have hIK : P ∩ Q ⊆ P ∪ Q := inter_subset_left.trans subset_union_left
  have hFI : IsPLHomeomorphInto 3 F (P ∩ Q) :=
    IsPLOn.isPLHomeomorphInto (hF.isPLOn.mono_of_isPolyhedron hI.isPolyhedron hIK)
      hI.isPolyhedron.isCompact (hF.injOn.mono hIK)
  have hFJ : F '' (r '' stdSimplexBoundary 2) = J := by
    have himage := (isPLCellOn_id_of_isPLBall hr).image hFI
    rw [hFD] at himage
    exact himage.boundary_eq hD
  obtain ⟨c, hcD, hcsub, hcP, hcQ, -⟩ :=
    exists_halfspace_chart_of_ball_pair hP hQ hr rfl hIP hIQ
  obtain ⟨H, hHs, hHt, hH⟩ := exists_openPartialHomeomorph_of_continuousOn_injOn
    (E := E3) isOpen_interior (hF.continuousOn.mono interior_subset)
      (hF.injOn.mono interior_subset)
  have hHt' : H.target = interior (C₁ ∪ C₂) := by
    rw [hHt, hF.image_interior, image_union, hFP, hFQ]
  let e := H.symm ≫ₕ c
  have hsource : D \ J ⊆ e.source := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hFD.symm.subset hx.1
    have hpJ : p ∉ r '' stdSimplexBoundary 2 := by
      intro hpJ
      have hxJ : F p ∈ J := hFJ ▸ mem_image_of_mem F hpJ
      exact hx.2 (hpx ▸ hxJ)
    have hpc : p ∈ c.source := hcD ⟨hp, hpJ⟩
    have hpH : p ∈ H.source := hHs ▸ hcsub hpc
    have hHx : H p = x := (hH p).trans hpx
    have hxHt : x ∈ H.target := hHx ▸ H.map_source hpH
    have hsymm : H.symm x = p := by rw [← hHx, H.left_inv hpH]
    exact ⟨hxHt, by change H.symm x ∈ c.source; rw [hsymm]; exact hpc⟩
  have hmem {T : Set E3} (hT : T ⊆ P ∪ Q) (y : M) (hy : y ∈ H.target) :
      y ∈ F '' T ↔ H.symm y ∈ T := by
    have hp : H.symm y ∈ P ∪ Q := interior_subset (hHs ▸ H.map_target hy)
    have hFy : F (H.symm y) = y := (hH _).symm.trans (H.right_inv hy)
    constructor
    · rintro ⟨p, hpT, hpy⟩
      have hpeq : p = H.symm y := hF.injOn (hT hpT) hp (hpy.trans hFy.symm)
      exact hpeq ▸ hpT
    · intro hpT
      exact ⟨H.symm y, hpT, hFy⟩
  have hside₁ (x : M) (hx : x ∈ e.source) : x ∈ C₁ ↔ 0 ≤ (e x).2 := by
    rw [← hFP, hmem subset_union_left x hx.1]
    exact hcP (H.symm x) hx.2
  have hside₂ (x : M) (hx : x ∈ e.source) : x ∈ C₂ ↔ (e x).2 ≤ 0 := by
    rw [← hFQ, hmem subset_union_right x hx.1]
    exact hcQ (H.symm x) hx.2
  refine ⟨e, hsource, fun _ hx => hHt' ▸ hx.1, hside₁, hside₂, ?_⟩
  intro x hx
  rw [← hmeet, mem_inter_iff, hside₁ x hx, hside₂ x hx]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
