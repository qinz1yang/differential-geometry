/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellCapDeletion
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellInterior

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem IsPLCellOn.inter_subset_boundary_of_isPLCellOn
    {C CB D DB I : Set M} (hC : IsPLCellOn 3 C CB) (hD : IsPLCellOn 3 D DB)
    (hI : IsPLCellOn 2 (C ∩ D) I) : C ∩ D ⊆ CB := by
  have hdis : interior C ∩ interior D = ∅ := by
    rw [← interior_inter]
    exact hI.interior_eq_empty_of_lt (by decide)
  intro x hx
  by_contra hxB
  have hxint : x ∈ interior C := hC.sdiff_boundary_eq_interior.subset ⟨hx.1, hxB⟩
  have hxcl : x ∈ closure (interior C ∩ interior D) :=
    isOpen_interior.inter_closure ⟨hxint, subset_closure_interior hD hx.2⟩
  simp only [hdis, closure_empty, mem_empty_iff_false] at hxcl

end DifferentialGeometry.Topology.PiecewiseLinear
