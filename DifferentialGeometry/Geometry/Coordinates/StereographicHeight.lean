module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry

def stereographicHeight (R t : ℝ) : ℝ :=
  (t ^ 2 - R ^ 2) / (t ^ 2 + R ^ 2)

def stereographicHeightInv (R q : ℝ) : ℝ :=
  R * Real.sqrt ((1 + q) / (1 - q))

@[simp]
theorem stereographicHeight_apply (R t : ℝ) :
    stereographicHeight R t = (t ^ 2 - R ^ 2) / (t ^ 2 + R ^ 2) := rfl

@[simp]
theorem stereographicHeightInv_apply (R q : ℝ) :
    stereographicHeightInv R q = R * Real.sqrt ((1 + q) / (1 - q)) := rfl

theorem stereographicHeightInv_sq (R q : ℝ) (hq : q ∈ Set.Ioo (-1 : ℝ) 1) :
    stereographicHeightInv R q ^ 2 = R ^ 2 * ((1 + q) / (1 - q)) := by
  have h1 : 0 < 1 - q := by linarith [hq.2]
  have hz : 0 ≤ (1 + q) / (1 - q) := div_nonneg (by linarith [hq.1]) h1.le
  rw [stereographicHeightInv, mul_pow, Real.sq_sqrt hz]

theorem stereographicHeightInv_pos (R q : ℝ) (hR : 0 < R)
    (hq : q ∈ Set.Ioo (-1 : ℝ) 1) : 0 < stereographicHeightInv R q := by
  have h1 : 0 < 1 - q := by linarith [hq.2]
  have hz : 0 < (1 + q) / (1 - q) := div_pos (by linarith [hq.1]) h1
  rw [stereographicHeightInv]
  exact mul_pos hR (Real.sqrt_pos.2 hz)

theorem contDiffAt_stereographicHeightInv (R q : ℝ) (hq : q ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (stereographicHeightInv R) q := by
  have h1 : 1 - q ≠ 0 := by linarith [hq.2]
  have hz : (1 + q) / (1 - q) ≠ 0 := div_ne_zero (by linarith [hq.1]) h1
  unfold stereographicHeightInv
  exact contDiffAt_const.mul
    (((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) h1).sqrt hz)

end DifferentialGeometry
