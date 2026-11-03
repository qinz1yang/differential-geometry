module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace MeasureTheory

theorem norm_integral_sub_le_holder_of_integral_eq_zero {V F : Type*}
    [NormedAddCommGroup V] [MeasureSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : V → ℝ) (_hK : Integrable K) (_hK0 : ∫ y, K y = 0)
    {r Kc : ℝ≥0} {f : V → F} (hf : HolderWith Kc r f) (x : V)
    (hmom : Integrable fun y => ‖y‖ ^ (r : ℝ) * ‖K y‖) :
    ‖∫ y, K y • (f (x - y) - f x)‖ ≤
      (Kc : ℝ) * ∫ y, ‖y‖ ^ (r : ℝ) * ‖K y‖ := by
  have hdist : ∀ y : V, dist (x - y) x = ‖y‖ := by
    intro y
    rw [dist_eq_norm]
    have h : (x - y) - x = -y := by abel
    rw [h, norm_neg]
  have hbound : ∀ y : V,
      ‖K y • (f (x - y) - f x)‖ ≤
        (Kc : ℝ) * (‖y‖ ^ (r : ℝ) * ‖K y‖) := by
    intro y
    have hy : ‖f (x - y) - f x‖ ≤ (Kc : ℝ) * ‖y‖ ^ (r : ℝ) := by
      have h := hf.dist_le (x - y) x
      rw [hdist y] at h
      simpa only [dist_eq_norm] using h
    calc
      ‖K y • (f (x - y) - f x)‖ = ‖K y‖ * ‖f (x - y) - f x‖ :=
        norm_smul _ _
      _ ≤ ‖K y‖ * ((Kc : ℝ) * ‖y‖ ^ (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = (Kc : ℝ) * (‖y‖ ^ (r : ℝ) * ‖K y‖) := by ring
  calc
    ‖∫ y, K y • (f (x - y) - f x)‖
        ≤ ∫ y, (Kc : ℝ) * (‖y‖ ^ (r : ℝ) * ‖K y‖) :=
      norm_integral_le_of_norm_le (hmom.const_mul (Kc : ℝ))
        (Filter.Eventually.of_forall hbound)
    _ = (Kc : ℝ) * ∫ y, ‖y‖ ^ (r : ℝ) * ‖K y‖ :=
      integral_const_mul _ _

theorem integral_smul_eq_integral_smul_sub_of_integral_eq_zero {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : V → ℝ) (hK : Integrable K) (hK0 : ∫ y, K y = 0)
    (f : V → F) (x : V) (hcancel : Integrable fun y => K y • (f (x - y) - f x)) :
    ∫ y, K y • f (x - y) = ∫ y, K y • (f (x - y) - f x) := by
  have hconst : Integrable fun y => K y • f x := hK.smul_const (f x)
  calc
    (∫ y, K y • f (x - y)) = ∫ y, (K y • (f (x - y) - f x) + K y • f x) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [smul_sub, sub_add_cancel]
    _ = (∫ y, K y • (f (x - y) - f x)) + ∫ y, K y • f x :=
      integral_add hcancel hconst
    _ = ∫ y, K y • (f (x - y) - f x) := by
      rw [integral_smul_const, hK0, zero_smul, add_zero]

end MeasureTheory
