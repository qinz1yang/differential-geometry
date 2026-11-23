/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.FinitePartition
public import DifferentialGeometry.Topology.PiecewiseLinear.CurveInclusion
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSurfaceComponentTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.FiberCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightIndex
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalCycles

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_finite_isPLSphere_decomposition_fiber
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hr : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    ∃ C : Set (Set E), C.Finite ∧ (∀ S ∈ C, IsPLSphere 1 S) ∧
      C.PairwiseDisjoint id ∧ K.space ∩ {x | ℓ x = r} = ⋃₀ C := by
  obtain ⟨G, hGfin, hGspace, hG⟩ := exists_isCombinatorialManifold_fiber K hK hdimE ℓ hℓ hr
  let _ : Finite G.faces := hGfin.to_subtype
  obtain ⟨C, hCfin, hCsphere, hCdisjoint, hCspace⟩ :=
    exists_finite_isPLSphere_decomposition_of_subset_fiber G hG hdimE ℓ hℓ
      (r := r) (hGspace.trans_le inter_subset_right)
  exact ⟨C, hCfin, hCsphere, hCdisjoint, hGspace.symm.trans hCspace⟩

theorem levelPolygons_eq_of_finite_disjoint_cover {S : Set E} (ℓ : E → ℝ) (r : ℝ)
    {C : Set (Set E)} (hC : C.Finite) (hCsphere : ∀ T ∈ C, IsPLSphere 1 T)
    (hdisjoint : C.PairwiseDisjoint id) (hcover : S ∩ {x | ℓ x = r} = ⋃₀ C) :
    levelPolygons S ℓ r = C := by
  rw [levelPolygons, hcover]
  exact setOf_isPLSphere_one_subset_sUnion_eq hC hCsphere hdisjoint

theorem finite_levelPolygons_of_ne_vertex_heights
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ} (hr : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    (levelPolygons K.space ℓ r).Finite := by
  obtain ⟨C, hC, hCsphere, hdisjoint, hcover⟩ :=
    exists_finite_isPLSphere_decomposition_fiber K hK hdimE ℓ hℓ hr
  rw [levelPolygons_eq_of_finite_disjoint_cover ℓ r hC hCsphere hdisjoint hcover]
  exact hC

theorem pairwiseDisjoint_levelPolygons_of_ne_vertex_heights
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ} (hr : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    (levelPolygons K.space ℓ r).PairwiseDisjoint id := by
  obtain ⟨C, hC, hCsphere, hdisjoint, hcover⟩ :=
    exists_finite_isPLSphere_decomposition_fiber K hK hdimE ℓ hℓ hr
  rw [levelPolygons_eq_of_finite_disjoint_cover ℓ r hC hCsphere hdisjoint hcover]
  exact hdisjoint

theorem sUnion_levelPolygons_of_ne_vertex_heights
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ} (hr : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    ⋃₀ levelPolygons K.space ℓ r = K.space ∩ {x | ℓ x = r} := by
  obtain ⟨C, hC, hCsphere, hdisjoint, hcover⟩ :=
    exists_finite_isPLSphere_decomposition_fiber K hK hdimE ℓ hℓ hr
  rw [levelPolygons_eq_of_finite_disjoint_cover ℓ r hC hCsphere hdisjoint hcover]
  exact hcover.symm

theorem isPLSphere_one_fiber_iff_isConnected
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ} (hr : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    IsPLSphere 1 (K.space ∩ {x | ℓ x = r}) ↔ IsConnected (K.space ∩ {x | ℓ x = r}) := by
  obtain ⟨C, hC, hCsphere, hdisjoint, hcover⟩ :=
    exists_finite_isPLSphere_decomposition_fiber K hK hdimE ℓ hℓ hr
  rw [hcover]
  exact isPLSphere_one_sUnion_iff_isConnected hC hCsphere hdisjoint

theorem isPLSphere_one_fiber_iff_encard_levelPolygons_eq_one
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ} (hr : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    IsPLSphere 1 (K.space ∩ {x | ℓ x = r}) ↔ (levelPolygons K.space ℓ r).encard = 1 := by
  obtain ⟨C, hC, hCsphere, hdisjoint, hcover⟩ :=
    exists_finite_isPLSphere_decomposition_fiber K hK hdimE ℓ hℓ hr
  rw [levelPolygons_eq_of_finite_disjoint_cover ℓ r hC hCsphere hdisjoint hcover, hcover]
  exact isPLSphere_one_sUnion_iff_encard_eq_one hC hCsphere hdisjoint
end DifferentialGeometry.Topology.PiecewiseLinear
