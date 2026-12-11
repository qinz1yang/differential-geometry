/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.ShrinkingLemma
public import DifferentialGeometry.Topology.PiecewiseLinear.CommonCircleNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.DualCellPiercingStability.Defs

@[expose] public section

open Set Topology
open DifferentialGeometry.Topology.Compactness
  (exists_perturbation_radius_preserving_containment_pairwise_disjoint)

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
def HasImageDerivedNeighborhoodSurfaceTraces
    (K : Geometry.SimplicialComplex ℝ E) (h : E → E) (N J S₀ S₁ : Set E) : Prop :=
  ∃ R L P₀ P₁ : Geometry.SimplicialComplex ℝ E,
    let d : ImageDerivedNeighborhoodSurfaceTracesData E := ⟨R, L, P₀, P₁⟩
    d.subdivisionFinite ∧ d.circleFinite ∧ d.surfaceFinite₀ ∧ d.surfaceFinite₁ ∧
    d.isSubdivision K ∧ d.circleSpaceEq J ∧ d.surfaceSpaceEq₀ S₀ ∧ d.surfaceSpaceEq₁ S₁ ∧
    d.surfaceSubcomplex₀ ∧ d.surfaceSubcomplex₁ ∧
    d.circleSubcomplex₀ ∧ d.circleSubcomplex₁ ∧
    d.surfaceTraceEq₀ h N S₀ ∧ d.surfaceTraceEq₁ h N S₁

namespace ImageDerivedNeighborhoodSurfaceTracesData

theorem to_hasImageDerivedNeighborhoodSurfaceTraces
    (d : ImageDerivedNeighborhoodSurfaceTracesData E)
    (K : Geometry.SimplicialComplex ℝ E) (h : E → E) (N J S₀ S₁ : Set E)
    (hsubdivisionFinite : d.subdivisionFinite) (hcircleFinite : d.circleFinite)
    (hsurfaceFinite₀ : d.surfaceFinite₀) (hsurfaceFinite₁ : d.surfaceFinite₁)
    (hisSubdivision : d.isSubdivision K) (hcircleSpaceEq : d.circleSpaceEq J)
    (hsurfaceSpaceEq₀ : d.surfaceSpaceEq₀ S₀) (hsurfaceSpaceEq₁ : d.surfaceSpaceEq₁ S₁)
    (hsurfaceSubcomplex₀ : d.surfaceSubcomplex₀)
    (hsurfaceSubcomplex₁ : d.surfaceSubcomplex₁)
    (hcircleSubcomplex₀ : d.circleSubcomplex₀) (hcircleSubcomplex₁ : d.circleSubcomplex₁)
    (hsurfaceTraceEq₀ : d.surfaceTraceEq₀ h N S₀)
    (hsurfaceTraceEq₁ : d.surfaceTraceEq₁ h N S₁) :
    HasImageDerivedNeighborhoodSurfaceTraces K h N J S₀ S₁ :=
  ⟨d.R, d.L, d.P₀, d.P₁, hsubdivisionFinite, hcircleFinite, hsurfaceFinite₀,
    hsurfaceFinite₁, hisSubdivision, hcircleSpaceEq, hsurfaceSpaceEq₀, hsurfaceSpaceEq₁,
    hsurfaceSubcomplex₀, hsurfaceSubcomplex₁, hcircleSubcomplex₀, hcircleSubcomplex₁,
    hsurfaceTraceEq₀, hsurfaceTraceEq₁⟩

end ImageDerivedNeighborhoodSurfaceTracesData

theorem hasImageDerivedNeighborhoodSurfaceTraces_iff_exists_data
    {K : Geometry.SimplicialComplex ℝ E} {h : E → E} {N J S₀ S₁ : Set E} :
    HasImageDerivedNeighborhoodSurfaceTraces K h N J S₀ S₁ ↔
      ∃ d : ImageDerivedNeighborhoodSurfaceTracesData E,
        d.subdivisionFinite ∧ d.circleFinite ∧ d.surfaceFinite₀ ∧ d.surfaceFinite₁ ∧
        d.isSubdivision K ∧ d.circleSpaceEq J ∧ d.surfaceSpaceEq₀ S₀ ∧
        d.surfaceSpaceEq₁ S₁ ∧ d.surfaceSubcomplex₀ ∧ d.surfaceSubcomplex₁ ∧
        d.circleSubcomplex₀ ∧ d.circleSubcomplex₁ ∧ d.surfaceTraceEq₀ h N S₀ ∧
        d.surfaceTraceEq₁ h N S₁ := by
  constructor
  · rintro ⟨R, L, P₀, P₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨⟨R, L, P₀, P₁⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · rintro ⟨⟨R, L, P₀, P₁⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨R, L, P₀, P₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

open Classical in
theorem IsCommonAnnularDerivedNeighborhood.hasImageDerivedNeighborhoodSurfaceTraces
    {K : Geometry.SimplicialComplex ℝ E} {N J S₀ S₁ : Set E}
    (hN : IsCommonAnnularDerivedNeighborhood K N J S₀ S₁)
    (h : E ≃ₜ E) : HasImageDerivedNeighborhoodSurfaceTraces K h N J S₀ S₁ := by
  obtain ⟨R, L, P₀, P₁, hRfin, hLfin, hP₀fin, hP₁fin, hRK, hLspace,
    hP₀space, hP₁space, hP₀R, hP₁R, hLP₀, hLP₁, -, -, htrace₀,
    htrace₁, -, -⟩ := hN
  refine ⟨R, L, P₀, P₁, hRfin, hLfin, hP₀fin, hP₁fin, hRK, hLspace,
    hP₀space, hP₁space, hP₀R, hP₁R, hLP₀, hLP₁, ?_, ?_⟩
  · change h '' N ∩ h '' S₀ = h '' (derivedNeighborhood P₀ L).space
    rw [← Set.image_inter h.injective, htrace₀]
  · change h '' N ∩ h '' S₁ = h '' (derivedNeighborhood P₁ L).space
    rw [← Set.image_inter h.injective, htrace₁]

theorem IsNestedCommonAnnularDerivedNeighborhood.exists_image_open_nesting
    {K : Geometry.SimplicialComplex ℝ E} {A B J S₀ S₁ : Set E}
    (hAB : IsNestedCommonAnnularDerivedNeighborhood K A B J S₀ S₁)
    (h : E ≃ₜ E) :
    ∃ O : Set E, IsOpen O ∧ h '' J ⊆ O ∧
      h '' B ⊆ O ∩ h '' K.space ∧ O ∩ h '' K.space ⊆ h '' A := by
  obtain ⟨-, -, O, hO, hJO, hBO, hOA⟩ := hAB
  refine ⟨h '' O, h.isOpenMap O hO, image_mono hJO, ?_, ?_⟩
  · rw [← Set.image_inter h.injective]
    exact image_mono hBO
  · rw [← Set.image_inter h.injective]
    exact image_mono hOA

open Classical in
theorem exists_perturbation_radius_of_pairwise_disjoint_nested_common_neighborhoods
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (A B J S₀ S₁ : ι → Set E)
    {U : Set E} (hU : IsOpen U)
    (hAB : ∀ i, IsNestedCommonAnnularDerivedNeighborhood K
      (A i) (B i) (J i) (S₀ i) (S₁ i))
    (hAU : ∀ i, A i ⊆ U)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : ι → E → E,
        (∀ i x, x ∈ A i → dist (g i x) x < δ) →
        (∀ i, g i '' A i ⊆ U) ∧
        Pairwise (fun i j => Disjoint (g i '' A i) (g j '' A j)) ∧
        Pairwise fun i j => Disjoint (g i '' B i) (g j '' B j) := by
  exact
    exists_perturbation_radius_preserving_containment_pairwise_disjoint
        A B (fun i => (hAB i).1.isPolyhedron.isCompact) hU hAU
        (fun i => (hAB i).inner_subset_outer) hdis

end DifferentialGeometry.Topology.PiecewiseLinear
