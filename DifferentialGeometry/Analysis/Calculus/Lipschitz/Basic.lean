module

public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_lipschitzOn_with_not_lipschitzWith_two :
    ∃ f : ℝ → ℝ, LipschitzOnWith 2 f (Icc (0 : ℝ) 1) ∧ ¬ LipschitzWith 2 f := by
  refine ⟨fun x => x ^ 2, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    have hfact : |x ^ 2 - y ^ 2| = |x - y| * |x + y| := by
      rw [← abs_mul]
      congr 1
      ring
    rw [hfact]
    have hsum : |x + y| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith only [hx.1, hy.1], by linarith only [hx.2, hy.2]⟩
    calc |x - y| * |x + y| ≤ |x - y| * 2 :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = 2 * |x - y| := by ring
  · rw [lipschitzWith_iff_dist_le_mul]
    intro h
    have h3 := h 3 0
    rw [Real.dist_eq, Real.dist_eq] at h3
    norm_num at h3

end DifferentialGeometry.Analysis
