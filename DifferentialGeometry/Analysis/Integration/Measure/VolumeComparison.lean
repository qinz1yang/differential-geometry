module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic

@[expose] public section

noncomputable section

open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem volume_lower_bound_of_two_sided_bounds {c C σ r : ℝ} {R V : ℝ≥0∞}
    (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) (hr : 0 < r)
    (hlower : ENNReal.ofReal c ≤ R)
    (hupper : R ≤ ENNReal.ofReal (C / (σ * r) ^ 3) * V + ENNReal.ofReal (c / 2)) :
    ENNReal.ofReal (c * σ ^ 3 / (2 * C)) * ENNReal.ofReal r ^ 3 ≤ V := by
  have hchain : ENNReal.ofReal c ≤
      ENNReal.ofReal (C / (σ * r) ^ 3) * V + ENNReal.ofReal (c / 2) := hlower.trans hupper
  have hsplit : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
    rw [← ENNReal.ofReal_add (half_pos hc).le (half_pos hc).le]
    congr 1
    ring
  rw [hsplit] at hchain
  have hhalf : ENNReal.ofReal (c / 2) ≤ ENNReal.ofReal (C / (σ * r) ^ 3) * V :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hchain
  have hCne : C ≠ 0 := hC.ne'
  have hsr3 : 0 < (σ * r) ^ 3 := pow_pos (mul_pos hσ hr) 3
  have hsr3ne : (σ * r) ^ 3 ≠ 0 := hsr3.ne'
  have hκ : 0 ≤ c * σ ^ 3 / (2 * C) := by positivity
  have hreal : c * σ ^ 3 / (2 * C) * r ^ 3 = c / 2 * ((σ * r) ^ 3 / C) := by
    field_simp
  have hone : C / (σ * r) ^ 3 * ((σ * r) ^ 3 / C) = 1 := by
    field_simp
  calc ENNReal.ofReal (c * σ ^ 3 / (2 * C)) * ENNReal.ofReal r ^ 3
      = ENNReal.ofReal (c / 2) * ENNReal.ofReal ((σ * r) ^ 3 / C) := by
        rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hκ, hreal,
          ENNReal.ofReal_mul (half_pos hc).le]
    _ ≤ ENNReal.ofReal (C / (σ * r) ^ 3) * V * ENNReal.ofReal ((σ * r) ^ 3 / C) :=
        mul_le_mul_left hhalf _
    _ = V := by
        rw [mul_comm (ENNReal.ofReal (C / (σ * r) ^ 3)) V, mul_assoc,
          ← ENNReal.ofReal_mul (div_pos hC hsr3).le, hone, _root_.ENNReal.ofReal_one, mul_one]

end DifferentialGeometry.Analysis
