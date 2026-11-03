/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem space_union_iUnion_residualCell_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (k : ℕ)
    (h : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = k + 1) (N : Set E) :
    N ∪ (⋃ t : {t : Finset E // t ∈ K.faces ∧ t.card = k + 1},
      closure (convexHull ℝ (t.1 : Set E) \ N)) = K.space ∪ N := by
  classical
  apply Subset.antisymm
  · refine union_subset subset_union_right (iUnion_subset fun t => ?_)
    exact (closure_minimal sdiff_subset
      (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed).trans
        ((K.convexHull_subset_space t.2.1).trans subset_union_left)
  · rintro x (hxK | hxN)
    · by_cases hxN : x ∈ N
      · exact Or.inl hxN
      · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
        obtain ⟨t, ht, hst, hcard⟩ := h s hs
        exact Or.inr (mem_iUnion.mpr ⟨⟨t, ht, hcard⟩, subset_closure
          ⟨convexHull_mono (Finset.coe_subset.mpr hst) hxs, hxN⟩⟩)
    · exact Or.inl hxN

end DifferentialGeometry.Topology.PiecewiseLinear
