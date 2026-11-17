module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBotTop

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem le_coe_of_untopD_le {M : WithTop ℝ} {u : ℝ} (hM : M ≠ ⊤) (h : M.untopD 0 ≤ u) :
    M ≤ (u : WithTop ℝ) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hM
  rw [← hm] at h ⊢
  rw [WithTop.untopD_coe] at h
  exact WithTop.coe_le_coe.mpr h

end DifferentialGeometry.Analysis
