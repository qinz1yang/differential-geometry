module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Field.Basic

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

private def phaseLine (t : ℝ) : ℂ := ((2 * Real.pi * t : ℝ) : ℂ)

private def phaseCurve (t : ℝ) : ℂ := Complex.exp (phaseLine t * Complex.I)

private theorem norm_phaseLine (t : ℝ) :
    ‖phaseLine t * Complex.I‖ = 2 * Real.pi * |t| := by
  rw [phaseLine, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

private theorem smul_inv_phaseLine {t : ℝ} (ht : t ≠ 0) :
    t⁻¹ • (phaseLine t * Complex.I) = (2 * Real.pi : ℂ) * Complex.I := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [phaseLine, Complex.real_smul, Complex.ofReal_inv]
  push_cast
  field_simp

private theorem norm_two_pi_I : ‖(2 * Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
  rw [norm_mul, Complex.norm_I, mul_one]
  simp [abs_of_pos Real.pi_pos]

private theorem tendsto_inv_smul_phaseCurve :
    Tendsto (fun t : ℝ => t⁻¹ • (phaseCurve t - 1)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((2 * Real.pi : ℂ) * Complex.I)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ => (2 * Real.pi) ^ 2 * |t|)
    (Eventually.of_forall fun t => norm_nonneg _) ?_ ?_
  · have hball : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| ≤ 1 / (2 * Real.pi) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (ε := 1 / (2 * Real.pi))
        (by positivity)] with t ht _
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
    filter_upwards [self_mem_nhdsWithin, hball] with t ht hmem
    have hzle : ‖phaseLine t * Complex.I‖ ≤ 1 := by
      rw [norm_phaseLine]
      calc 2 * Real.pi * |t| ≤ 2 * Real.pi * (1 / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hmem (by positivity)
        _ = 1 := by field_simp
    have htaylor := Complex.norm_exp_sub_one_sub_id_le hzle
    have hsmul := smul_inv_phaseLine ht
    have hdiff : t⁻¹ • (phaseCurve t - 1) - (2 * Real.pi : ℂ) * Complex.I =
        t⁻¹ • (Complex.exp (phaseLine t * Complex.I) - 1 - phaseLine t * Complex.I) := by
      rw [phaseCurve, ← hsmul, ← smul_sub]
    rw [hdiff]
    calc ‖t⁻¹ • (Complex.exp (phaseLine t * Complex.I) - 1 - phaseLine t * Complex.I)‖
        = |t⁻¹| * ‖Complex.exp (phaseLine t * Complex.I) - 1 - phaseLine t * Complex.I‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |t⁻¹| * ‖phaseLine t * Complex.I‖ ^ 2 :=
          mul_le_mul_of_nonneg_left htaylor (abs_nonneg _)
      _ = (2 * Real.pi) ^ 2 * |t| := by
          rw [norm_phaseLine]
          have htne : |t| ≠ 0 := abs_ne_zero.mpr ht
          rw [abs_inv, inv_mul_eq_div]
          field_simp
  · have hc : Continuous fun t : ℝ => (2 * Real.pi) ^ 2 * |t| :=
      continuous_const.mul continuous_abs
    have hcont : Tendsto (fun t : ℝ => (2 * Real.pi) ^ 2 * |t|) (𝓝[≠] (0 : ℝ))
        (𝓝 0) := by
      have h := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ) (a := (0 : ℝ)))
      simpa using h
    exact hcont

theorem not_differentiableAt_norm_exp_two_pi_I_mul_sub_one :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ => ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1‖) 0 := by
  change ¬ DifferentiableAt ℝ (fun t : ℝ => ‖phaseCurve t - 1‖) 0
  intro hd
  have hzero : ‖phaseCurve 0 - 1‖ = 0 := by simp [phaseCurve, phaseLine]
  have hright : Tendsto (fun t : ℝ => t⁻¹ * ‖phaseCurve t - 1‖) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (fun t : ℝ => ‖phaseCurve t - 1‖) 0)) :=
    (hd.hasDerivAt.tendsto_slope_zero_right).congr'
      (Eventually.of_forall fun t => by simp [hzero])
  have hleft : Tendsto (fun t : ℝ => t⁻¹ * ‖phaseCurve t - 1‖) (𝓝[<] (0 : ℝ))
      (𝓝 (deriv (fun t : ℝ => ‖phaseCurve t - 1‖) 0)) :=
    (hd.hasDerivAt.tendsto_slope_zero_left).congr'
      (Eventually.of_forall fun t => by simp [hzero])
  have hnormRight : Tendsto (fun t : ℝ => ‖t⁻¹ • (phaseCurve t - 1)‖) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Real.pi)) := by
    have h := (continuous_norm.tendsto ((2 * Real.pi : ℂ) * Complex.I)).comp
      (tendsto_inv_smul_phaseCurve.mono_left (nhdsGT_le_nhdsNE 0))
    rw [Function.comp_def, norm_two_pi_I] at h
    exact h
  have hnormLeft : Tendsto (fun t : ℝ => ‖t⁻¹ • (phaseCurve t - 1)‖) (𝓝[<] (0 : ℝ))
      (𝓝 (2 * Real.pi)) := by
    have h := (continuous_norm.tendsto ((2 * Real.pi : ℂ) * Complex.I)).comp
      (tendsto_inv_smul_phaseCurve.mono_left (nhdsLT_le_nhdsNE 0))
    rw [Function.comp_def, norm_two_pi_I] at h
    exact h
  have heqRight : (fun t : ℝ => ‖t⁻¹ • (phaseCurve t - 1)‖) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => t⁻¹ * ‖phaseCurve t - 1‖) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have heqLeft : (fun t : ℝ => -‖t⁻¹ • (phaseCurve t - 1)‖) =ᶠ[𝓝[<] (0 : ℝ)]
      (fun t : ℝ => t⁻¹ * ‖phaseCurve t - 1‖) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hneg : t⁻¹ < 0 := inv_neg''.mpr ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg hneg]
    ring
  have hright2 : Tendsto (fun t : ℝ => t⁻¹ * ‖phaseCurve t - 1‖) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Real.pi)) := hnormRight.congr' heqRight
  have hleft2 : Tendsto (fun t : ℝ => t⁻¹ * ‖phaseCurve t - 1‖) (𝓝[<] (0 : ℝ))
      (𝓝 (-(2 * Real.pi))) := hnormLeft.neg.congr' heqLeft
  have h1 : deriv (fun t : ℝ => ‖phaseCurve t - 1‖) 0 = 2 * Real.pi :=
    tendsto_nhds_unique hright hright2
  have h2 : deriv (fun t : ℝ => ‖phaseCurve t - 1‖) 0 = -(2 * Real.pi) :=
    tendsto_nhds_unique hleft hleft2
  have hsum : (2 : ℝ) * Real.pi = -(2 * Real.pi) := h1.symm.trans h2
  linarith [Real.pi_pos]

end DifferentialGeometry.Analysis
