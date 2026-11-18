module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem exists_eta_le_of_pow_sub_lt (p : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), η ≤ ε ∧ ∀ r : ℝ, 1 < r → r < 1 + η →
      2 * (r ^ p - 1) < δ := by
  have hf : ContinuousAt (fun r : ℝ => 2 * (r ^ p - 1)) 1 :=
    continuousAt_const.mul ((continuousAt_id.pow p).sub continuousAt_const)
  obtain ⟨ρ, hρ, hclose⟩ := Metric.continuousAt_iff.mp hf δ hδ
  refine ⟨min ε ρ, lt_min hε hρ, min_le_left _ _, ?_⟩
  intro r hr hsmall
  have hd : dist r 1 < ρ := by
    rw [Real.dist_eq, abs_of_pos (by linarith : 0 < r - 1)]
    exact lt_of_lt_of_le (by linarith) (min_le_right ε ρ)
  have hh := hclose hd
  simp only [one_pow, sub_self, mul_zero, dist_zero_right, Real.norm_eq_abs] at hh
  exact lt_of_le_of_lt (le_abs_self (2 * (r ^ p - 1))) hh

end DifferentialGeometry.Analysis
