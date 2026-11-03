module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace MeasureTheory

theorem norm_integral_kernel_smul_sub_le_of_holder
    {V F : Type*} [NormedAddCommGroup V] [MeasureSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : V → ℝ} {f : V → F} {alpha : ℝ≥0} {C : ℝ≥0}
    (hK : Integrable (fun y : V => ‖K y‖ * ‖y‖ ^ (alpha : ℝ)))
    (hf : HolderWith C alpha f) (x : V) :
    ‖∫ y : V, K y • (f (x - y) - f x)‖ ≤
      (C : ℝ) * ∫ y : V, ‖K y‖ * ‖y‖ ^ (alpha : ℝ) := by
  have hdist : ∀ y : V, dist (f (x - y)) (f x) ≤
      (C : ℝ) * dist (x - y) x ^ (alpha : ℝ) := fun y => hf.dist_le _ _
  have hdist' : ∀ y : V, dist (x - y) x = ‖y‖ := by
    intro y
    rw [dist_eq_norm]
    have : (x - y) - x = -y := by abel
    rw [this, norm_neg]
  calc
    ‖∫ y : V, K y • (f (x - y) - f x)‖ ≤
        ∫ y : V, (C : ℝ) * (‖K y‖ * ‖y‖ ^ (alpha : ℝ)) := by
      apply norm_integral_le_of_norm_le (hK.const_mul (C : ℝ))
      filter_upwards with y
      rw [norm_smul, ← dist_eq_norm]
      calc
        ‖K y‖ * dist (f (x - y)) (f x) ≤
            ‖K y‖ * ((C : ℝ) * ‖y‖ ^ (alpha : ℝ)) :=
          mul_le_mul_of_nonneg_left (by simpa only [hdist' y] using hdist y) (norm_nonneg _)
        _ = (C : ℝ) * (‖K y‖ * ‖y‖ ^ (alpha : ℝ)) := by ring
    _ = (C : ℝ) * ∫ y : V, ‖K y‖ * ‖y‖ ^ (alpha : ℝ) := by
      rw [integral_const_mul]

theorem integral_kernel_smul_eq_centered_of_integral_eq_zero
    {V F : Type*} [NormedAddCommGroup V] [MeasureSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : V → ℝ} {f : V → F}
    (hK : Integrable K) (hzero : ∫ y : V, K y = 0)
    (x : V) (hconv : Integrable (fun y : V => K y • f (x - y))) :
    (∫ y : V, K y • f (x - y)) =
      ∫ y : V, K y • (f (x - y) - f x) := by
  have hconst : Integrable (fun y : V => K y • f x) := hK.smul_const (f x)
  have hpoint : (fun y : V => K y • (f (x - y) - f x)) =
      fun y : V => K y • f (x - y) - K y • f x := by
    funext y
    rw [smul_sub]
  rw [hpoint, integral_sub hconv hconst, integral_smul_const, hzero, zero_smul, sub_zero]

end MeasureTheory
