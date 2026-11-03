module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis

theorem mul_norm_sq_le_inner_of_ae_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w d : Lp ℝ 2 μ) (v : α → ℝ) (c : ℝ)
    (hd : d =ᵐ[μ] fun x => v x * w x) (hv : ∀ᵐ x ∂μ, c ≤ v x) :
    c * ‖w‖ ^ 2 ≤ inner ℝ w d := by
  rw [L2.inner_def]
  have hsq : c * ‖w‖ ^ 2 = ∫ x, c * (w x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [RCLike.inner_apply, conj_trivial, pow_two]
  rw [hsq]
  have h1 : Integrable (fun x => c * (w x) ^ 2) μ := by
    refine ((Lp.memLp w).norm.integrable_sq.const_mul c).congr ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs, sq_abs]
  have h2 : Integrable (fun x => inner ℝ (w x) (d x)) μ := by
    refine ((Lp.memLp w).integrable_mul (Lp.memLp d)).congr ?_
    filter_upwards with x
    simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  refine integral_mono_ae h1 h2 ?_
  filter_upwards [hd, hv] with x hdx hvx
  change c * (w x) ^ 2 ≤ inner ℝ (w x) (d x)
  rw [hdx]
  have hh := mul_le_mul_of_nonneg_right hvx (sq_nonneg (w x))
  simpa only [RCLike.inner_apply, conj_trivial, pow_two, mul_assoc, mul_left_comm] using hh

end DifferentialGeometry.Analysis
