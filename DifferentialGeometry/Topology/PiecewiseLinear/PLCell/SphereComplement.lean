/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ChartImagePLCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCellTopology

@[expose] public section

open Set
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem exists_isPLHomeomorphOn_stdSimplex_of_isPLCellOn {d : ℕ} {S B : Set E3}
    (hS : IsPLCellOn d S B) : ∃ q : (Fin (d + 1) → ℝ) → E3,
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) S ∧
        B = q '' stdSimplexBoundary d := by
  obtain ⟨q, hq, hB⟩ := hS.exists_isPLHomeomorphOn_image_chart
    (StructureGroupoid.chart_mem_maximalAtlas (plGroupoid 3) (0 : E3))
    (by rw [chartAt_self_eq]; exact subset_univ S)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, image_id] at hq hB
  exact ⟨q, hq, hB⟩

theorem IsPLCellOn.inter_closure_sdiff_of_isPLSphere {k : ℕ} {S Z Zb : Set E3}
    (hS : IsPLSphere k S) (hZ : IsPLCellOn k Z Zb) (hZS : Z ⊆ S) :
    Z ∩ closure (S \ Z) = Zb := by
  obtain ⟨q, hq, hZb⟩ := exists_isPLHomeomorphOn_stdSimplex_of_isPLCellOn hZ
  by_cases hk : k = 0
  · subst k
    rw [hZb, stdSimplexBoundary_zero, image_empty]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxZ, hxcl⟩
    have hSfin : S.Finite := hS.finite_of_zero
    rw [hSfin.sdiff.isClosed.closure_eq] at hxcl
    exact hxcl.2 hxZ
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
    let _ : Finite K.faces := hKfin.to_subtype
    have hKman : IsCombinatorialManifold (n + 1) K := by
      apply IsPLSphere.isCombinatorialManifold
      rw [hKS]
      exact hS
    have hZS' : Z ⊆ K.space := by
      rw [hKS]
      exact hZS
    have hcl := IsCombinatorialManifold.inter_closure_sdiff_eq_image_stdSimplexBoundary
      K hKman hq hZS'
    rw [hKS] at hcl
    rw [hZb]
    exact hcl

end DifferentialGeometry.Topology.PiecewiseLinear
