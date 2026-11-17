module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem deriv_pos_of_nonneg_right {q : ℝ → ℝ} (hq : DifferentiableAt ℝ q 0) (hq0 : q 0 = 0)
    (hne : deriv q 0 ≠ 0) (hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ q s) : 0 < deriv q 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exfalso
    have ht := hq.hasDerivAt.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (q (0 + t) - q 0) < 0 :=
      ht.eventually (gt_mem_nhds hlt)
    have hpos' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, h1, h2, h3⟩ := (hev.and (hpos.and hpos')).exists
    rw [zero_add, hq0, sub_zero, smul_eq_mul] at h1
    have : 0 ≤ t⁻¹ * q t := mul_nonneg (inv_nonneg.mpr h3.le) h2
    linarith
  · exact hgt

end DifferentialGeometry.Analysis
