module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped NNReal

namespace LipschitzWith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem convolution {k : ℝ → ℝ} (hk : 0 ≤ k) (hki : Integrable k)
    (hk1 : (∫ t, k t ∂volume) = 1) {f : ℝ → F} {C : ℝ≥0}
    (hf : LipschitzWith C f)
    (hint : ∀ x, Integrable (fun t => k t • f (x - t)) (volume : Measure ℝ)) :
    LipschitzWith C (MeasureTheory.convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) volume) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [convolution_def, lsmul_apply, dist_eq_norm]
  rw [← integral_sub (hint x) (hint y)]
  calc
    ‖∫ t, k t • f (x - t) - k t • f (y - t) ∂volume‖ ≤
        ∫ t, k t * ((C : ℝ) * ‖x - y‖) ∂volume := by
      apply norm_integral_le_of_norm_le (hki.mul_const _)
      filter_upwards [] with t
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk t)]
      apply mul_le_mul_of_nonneg_left _ (hk t)
      simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hf.dist_le_mul (x - t) (y - t)
    _ = (C : ℝ) * ‖x - y‖ := by rw [integral_mul_const, hk1, one_mul]

end LipschitzWith
