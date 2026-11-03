module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

set_option autoImplicit false

open Metric Set

theorem IsCompact.exists_slab_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {V : Set (E × F)} (hV : IsOpen V)
    (hKV : ∀ z ∈ K, (z, 0) ∈ V) :
    ∃ η > 0, ∀ z ∈ K, ∀ s : F, ‖s‖ < η → (z, s) ∈ V := by
  have hK' : IsCompact (K ×ˢ ({0} : Set F)) := hK.prod isCompact_singleton
  have hKV' : K ×ˢ ({0} : Set F) ⊆ V := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact hKV z hz
  obtain ⟨ε, hε, hεV⟩ := hK'.exists_cthickening_subset_open hV hKV'
  refine ⟨ε, hε, fun z hz s hs => hεV ?_⟩
  refine mem_cthickening_of_dist_le (z, s) (z, 0) ε (K ×ˢ ({0} : Set F)) ⟨hz, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le hε.le hs.le
