module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_time_of_tendsto_atTop_of_compact {M : Type*} [TopologicalSpace M]
    [CompactSpace M] {α : Type*} {f : ℝ × M → ℝ}
    {a T : ℝ} (hf : ContinuousOn f (Ico a T ×ˢ (univ : Set M)))
    {l : Filter α} {x : α → M} {t : α → ℝ}
    (ht : ∀ᶠ i in l, t i ∈ Ico a T)
    (h : Tendsto (fun i => f (t i, x i)) l atTop) :
    Tendsto t l (𝓝 T) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hba : b < a
    · filter_upwards [ht] with i hi
      exact hba.trans_le hi.1
    · have hab : a ≤ b := le_of_not_gt hba
      have hK : IsCompact (Icc a b ×ˢ (univ : Set M)) :=
        isCompact_Icc.prod isCompact_univ
      have hsub : Icc a b ×ˢ (univ : Set M) ⊆ Ico a T ×ˢ (univ : Set M) :=
        prod_mono (fun _ hz => ⟨hz.1, hz.2.trans_lt hb⟩) subset_rfl
      obtain ⟨B, hB⟩ := hK.bddAbove_image (hf.mono hsub)
      filter_upwards [ht, h.eventually_gt_atTop B] with i hi hBi
      by_contra hnot
      have htib : t i ≤ b := le_of_not_gt hnot
      have hbound := hB ⟨(t i, x i), ⟨⟨hi.1, htib⟩, mem_univ _⟩, rfl⟩
      exact (not_lt_of_ge hbound) hBi
  · intro b hb
    filter_upwards [ht] with i hi
    exact hi.2.trans hb

end DifferentialGeometry.Analysis
