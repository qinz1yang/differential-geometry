/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.FinitePartition
public import DifferentialGeometry.Topology.PiecewiseLinear.CurveInclusion

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem setOf_isPLSphere_one_subset_sUnion_eq {C : Set (Set E)} (hC : C.Finite)
    (hCsphere : ∀ S ∈ C, IsPLSphere 1 S) (hdisjoint : C.PairwiseDisjoint id) :
    {S | IsPLSphere 1 S ∧ S ⊆ ⋃₀ C} = C := by
  ext S
  constructor
  · rintro ⟨hS, hSC⟩
    obtain ⟨T, ⟨hTC, hST⟩, -⟩ := existsUnique_subset_of_isConnected_of_finite_closed_partition
      hS.isConnected_one hC (fun T hT => (hCsphere T hT).isPolyhedron.isClosed) hdisjoint hSC
    exact eq_of_subset_of_isPLSphere_one hS (hCsphere T hTC) hST ▸ hTC
  · intro hS
    exact ⟨hCsphere S hS, subset_sUnion_of_mem hS⟩

theorem isPLSphere_one_sUnion_iff_isConnected {C : Set (Set E)} (hC : C.Finite)
    (hCsphere : ∀ S ∈ C, IsPLSphere 1 S) (hdisjoint : C.PairwiseDisjoint id) :
    IsPLSphere 1 (⋃₀ C) ↔ IsConnected (⋃₀ C) := by
  refine ⟨fun h => h.isConnected_one, fun h => ?_⟩
  obtain ⟨T, ⟨hTC, hsub⟩, -⟩ := existsUnique_subset_of_isConnected_of_finite_closed_partition h hC
    (fun T hT => (hCsphere T hT).isPolyhedron.isClosed) hdisjoint Subset.rfl
  exact Subset.antisymm hsub (subset_sUnion_of_mem hTC) ▸ hCsphere T hTC

theorem isPLSphere_one_sUnion_iff_encard_eq_one {C : Set (Set E)} (hC : C.Finite)
    (hCsphere : ∀ S ∈ C, IsPLSphere 1 S) (hdisjoint : C.PairwiseDisjoint id) :
    IsPLSphere 1 (⋃₀ C) ↔ C.encard = 1 := by
  constructor
  · intro h
    have hconn : IsConnected (⋃₀ C) :=
      (isPLSphere_one_sUnion_iff_isConnected hC hCsphere hdisjoint).mp h
    obtain ⟨T, ⟨hTC, hsub⟩, -⟩ := existsUnique_subset_of_isConnected_of_finite_closed_partition
      hconn hC (fun T hT => (hCsphere T hT).isPolyhedron.isClosed) hdisjoint Subset.rfl
    have hCT : C = {T} := by
      apply Subset.antisymm
      · intro U hU
        have hUT : U ⊆ T := (subset_sUnion_of_mem hU).trans hsub
        have hUT' : U = T :=
          eq_of_subset_of_isPLSphere_one (hCsphere U hU) (hCsphere T hTC) hUT
        simp [hUT']
      · exact singleton_subset_iff.mpr hTC
    rw [hCT]
    simp
  · intro h
    obtain ⟨T, rfl⟩ := Set.encard_eq_one.mp h
    simpa only [sUnion_singleton] using hCsphere T (mem_singleton T)

end DifferentialGeometry.Topology.PiecewiseLinear
