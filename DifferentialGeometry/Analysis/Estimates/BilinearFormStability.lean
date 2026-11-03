module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Metric

namespace DifferentialGeometry.Analysis

theorem bilinearForm_equivOn_ball_of_norm_fderiv_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E →L[ℝ] E →L[ℝ] ℝ} {s C : ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hzero : F 0 = innerSL ℝ)
    (hdiff : ∀ z ∈ Metric.ball (0 : E) s, DifferentiableAt ℝ F z)
    (hderiv : ∀ z ∈ Metric.ball (0 : E) s, ‖fderiv ℝ F z‖ ≤ C) :
    ∀ z ∈ Metric.ball (0 : E) (min s (1 / (2 * C + 1))), ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ F z v v ∧ F z v v ≤ 2 * ‖v‖ ^ 2 := by
  have hden : 0 < 2 * C + 1 := by linarith
  have h0 : (0 : E) ∈ Metric.ball (0 : E) s := Metric.mem_ball_self hs
  intro z hz v
  have hzs : z ∈ Metric.ball (0 : E) s :=
    _root_.Metric.ball_subset_ball (min_le_left _ _) hz
  have hzr : ‖z‖ ≤ 1 / (2 * C + 1) := by
    have h := Metric.mem_ball.mp hz
    rw [dist_zero_right] at h
    exact le_of_lt (lt_of_lt_of_le h (min_le_right _ _))
  have hnorm : ‖F z - F 0‖ ≤ C * ‖z‖ := by
    have hmean := (convex_ball (0 : E) s).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) hdiff hderiv h0 hzs
    rw [sub_zero] at hmean
    exact hmean
  have hdist : ‖F z - F 0‖ ≤ 1 / 2 := by
    calc ‖F z - F 0‖ ≤ C * ‖z‖ := hnorm
      _ ≤ C * (1 / (2 * C + 1)) := mul_le_mul_of_nonneg_left hzr hC
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hden]
        nlinarith
  have h0vv : F 0 v v = ‖v‖ ^ 2 := by
    rw [hzero, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hbound : |F z v v - ‖v‖ ^ 2| ≤ (1 / 2) * ‖v‖ ^ 2 := by
    calc |F z v v - ‖v‖ ^ 2| = ‖F z v v - ‖v‖ ^ 2‖ := (Real.norm_eq_abs _).symm
      _ = ‖(F z - F 0) v v‖ := by
        rw [sub_apply, sub_apply, h0vv]
      _ ≤ ‖F z - F 0‖ * ‖v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ v v
      _ ≤ (1 / 2) * ‖v‖ * ‖v‖ := by gcongr
      _ = (1 / 2) * ‖v‖ ^ 2 := by ring
  have hle := (abs_le.mp hbound).1
  have hge := (abs_le.mp hbound).2
  constructor <;> nlinarith [sq_nonneg ‖v‖]

end DifferentialGeometry.Analysis
