module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_pos_subset_Icc_of_isCompact {K : Set ℝ} {a b : ℝ} (hab : a < b)
    (hK : IsCompact K) (hKI : K ⊆ Ioo a b) :
    ∃ δ > 0, K ⊆ Icc (a + δ) (b - δ) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨(b - a) / 2, by linarith, by simp⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨x1, hx1, hmax⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
  have hax0 : a < x0 := (hKI hx0).1
  have hx1b : x1 < b := (hKI hx1).2
  refine ⟨min ((x0 - a) / 2) ((b - x1) / 2), lt_min (by linarith) (by linarith), ?_⟩
  intro x hx
  have hx0x : x0 ≤ x := hmin hx
  have hxx1 : x ≤ x1 := hmax hx
  have hleft : min ((x0 - a) / 2) ((b - x1) / 2) ≤ (x0 - a) / 2 := min_le_left _ _
  have hright : min ((x0 - a) / 2) ((b - x1) / 2) ≤ (b - x1) / 2 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

end DifferentialGeometry.Topology
