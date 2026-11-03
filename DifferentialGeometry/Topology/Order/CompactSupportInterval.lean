module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Support

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem exists_nested_Ioo_of_isCompact_subset_Ioi
    {K : Set ℝ} {r : ℝ} (hK : IsCompact K) (hKr : K ⊆ Ioi r) :
    ∃ a a' c' c : ℝ, r < a ∧ a < a' ∧ a' ≤ c' ∧ c' < c ∧ K ⊆ Ioo a' c' := by
  obtain ⟨m, hrm, hm⟩ :=
    hK.exists_forall_le' (f := fun t : ℝ => t) continuousOn_id (fun t ht => hKr ht)
  obtain ⟨a, hra, ham⟩ := exists_between hrm
  obtain ⟨a', haa', ha'm⟩ := exists_between ham
  obtain ⟨B, hB⟩ := hK.bddAbove
  obtain ⟨c', hc'⟩ := exists_gt (max B a')
  obtain ⟨c, hc⟩ := exists_gt c'
  refine ⟨a, a', c', c, hra, haa', (le_max_right B a').trans hc'.le, hc, ?_⟩
  intro t ht
  exact ⟨ha'm.trans_le (hm t ht), ((hB ht).trans (le_max_left B a')).trans_lt hc'⟩

theorem exists_nested_Ioo_of_hasCompactSupport
    {E : Type*} [TopologicalSpace E] {psi : ℝ × E → ℝ} {r : ℝ} {T : Set E}
    (hpsi_c : HasCompactSupport psi) (hpsi_s : tsupport psi ⊆ Ioi r ×ˢ T) :
    ∃ a a' c' c : ℝ, r < a ∧ a < a' ∧ a' ≤ c' ∧ c' < c ∧
      tsupport psi ⊆ Ioo a' c' ×ˢ T := by
  have hK : IsCompact (Prod.fst '' tsupport psi) := hpsi_c.image continuous_fst
  have hKr : Prod.fst '' tsupport psi ⊆ Ioi r := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hpsi_s hz).1
  obtain ⟨a, a', c', c, hra, haa', ha'c', hc'c, hKac⟩ :=
    exists_nested_Ioo_of_isCompact_subset_Ioi hK hKr
  refine ⟨a, a', c', c, hra, haa', ha'c', hc'c, ?_⟩
  intro z hz
  exact ⟨hKac ⟨z, hz, rfl⟩, (hpsi_s hz).2⟩

end DifferentialGeometry.Topology
