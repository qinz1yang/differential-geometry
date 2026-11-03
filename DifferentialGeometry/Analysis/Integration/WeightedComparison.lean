module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem weighted_integral_le_of_density_inequality {E W V : ℝ → ℝ} {F : ℝ → ℝ}
    {K C Θ L s t : ℝ} (hst : s ≤ t) (hC : 0 ≤ C)
    (hEcont : ContinuousOn E (Icc s t))
    (hEd : ∀ τ ∈ Ioo s t, HasDerivWithinAt E (derivWithin E (Icc s t) τ) (Ioi τ) τ)
    (hWle : ∀ τ ∈ Ioo s t, W τ ≤ Θ)
    (hVle : ∀ τ ∈ Ioo s t, V τ ≤ L)
    (hFn : ∀ τ ∈ Ioo s t, 0 ≤ F τ + K)
    (hFint : IntervalIntegrable (fun τ => F τ + K) volume s t)
    (hbound : ∀ τ ∈ Ioo s t,
      derivWithin E (Icc s t) τ ≤ (F τ + K) * W τ + C * V τ) :
    E t ≤ E s + Θ * (∫ τ in s..t, (F τ + K)) + C * L * (t - s) := by
  have hbound' : ∀ τ ∈ Ioo s t,
      derivWithin E (Icc s t) τ ≤ (F τ + K) * Θ + C * L := by
    intro τ hτ
    have h1 : (F τ + K) * W τ ≤ (F τ + K) * Θ :=
      mul_le_mul_of_nonneg_left (hWle τ hτ) (hFn τ hτ)
    have h2 : C * V τ ≤ C * L := mul_le_mul_of_nonneg_left (hVle τ hτ) hC
    linarith [hbound τ hτ, h1, h2]
  have hint : IntervalIntegrable (fun τ => (F τ + K) * Θ + C * L) volume s t :=
    (hFint.mul_const Θ).add intervalIntegrable_const
  have hi := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst hEcont hEd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp hint) hbound'
  rw [intervalIntegral.integral_add (hFint.mul_const Θ) intervalIntegrable_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  linarith

end DifferentialGeometry.Analysis
