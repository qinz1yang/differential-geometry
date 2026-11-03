module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

theorem le_of_forall_zero_eq_of_strictMono {h N : ℝ → ℝ} {t b r : ℝ} (htb : t < b)
    (hh : ContinuousOn h (Icc t b)) (hb : h b ≤ 0)
    (hN : StrictMonoOn N (Icc t b)) (hNt : r ≤ N t)
    (hzero : ∀ v ∈ Icc t b, h v = 0 → N v = r) : h t ≤ 0 := by
  by_contra hn
  have htpos : 0 < h t := lt_of_not_ge hn
  obtain ⟨v, hv, hvzero⟩ := intermediate_value_Icc' htb.le hh
    (show (0 : ℝ) ∈ Icc (h b) (h t) from ⟨hb, htpos.le⟩)
  have htv : t < v := lt_of_le_of_ne hv.1 fun hvt => htpos.ne' (hvt ▸ hvzero)
  have hlt := hN (left_mem_Icc.mpr htb.le) hv htv
  rw [hzero v hv hvzero] at hlt
  exact (not_lt_of_ge hNt) hlt

end DifferentialGeometry.Analysis
