module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

namespace DifferentialGeometry.Topology.Metric

open Set

theorem exists_mem_frontier_eq_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hWb : Bornology.IsBounded W) (hWc : IsClosed W)
    {u d : E} (hu : u ∈ W) (hd : d ≠ 0) :
    ∃ f ∈ frontier W, ∃ t : ℝ, 0 ≤ t ∧ f = u - t • d := by
  by_cases hfu : u ∈ frontier W
  · exact ⟨u, hfu, 0, le_rfl, by simp⟩
  have huint : u ∈ interior W := by
    by_contra h
    exact hfu ⟨subset_closure hu, h⟩
  by_contra hno
  push Not at hno
  set R := (fun t : ℝ => u - t • d) '' Ici 0 with hR
  have hRc : IsPreconnected R :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hRsub : R ⊆ interior W ∪ Wᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hW : u - t • d ∈ W
    · left
      by_contra hint
      exact hno _ ⟨subset_closure hW, hint⟩ t ht rfl
    · exact Or.inr hW
  have hRint : R ⊆ interior W := IsPreconnected.subset_left_of_subset_union isOpen_interior
    hWc.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hRsub
    ⟨u, ⟨0, self_mem_Ici, by simp⟩, huint⟩ hRc
  obtain ⟨D, hD⟩ := hWb.subset_closedBall u
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  set t := (|D| + 1) / ‖d‖ with ht
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hdn.le
  have hmem := hD (interior_subset (hRint ⟨t, ht0, rfl⟩))
  rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht0, ht, div_mul_cancel₀ _ hdn.ne'] at hmem
  have := le_abs_self D
  linarith

end DifferentialGeometry.Topology.Metric
