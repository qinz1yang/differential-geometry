module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

theorem weighted_energy_inequality {W dW mass dissipation source : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hdW : ContinuousOn dW (Icc a b))
    (hW : ∀ t ∈ Icc a b, HasDerivAt W (dW t) t)
    (hW0 : ∀ t ∈ Icc a b, 0 ≤ W t) (hM : ContDiff ℝ 1 mass)
    (hdiss : ContinuousOn dissipation (Icc a b))
    (hsource : ContinuousOn source (Icc a b))
    (hpoint : ∀ t ∈ Icc a b, dissipation t ≤ deriv mass t + source t) :
    W a * mass a - W b * mass b + (∫ t in a..b, W t * dissipation t) ≤
      ∫ t in a..b, (-dW t) * mass t + W t * source t := by
  have hWcont : ContinuousOn W (Icc a b) :=
    fun t ht => (hW t ht).continuousAt.continuousWithinAt
  have hdM : ContinuousOn (deriv mass) (Icc a b) :=
    hM.continuous_deriv_one.continuousOn
  let P : ℝ → ℝ := fun t => W t * mass t
  let P' : ℝ → ℝ := fun t => dW t * mass t + W t * deriv mass t
  have hPcont : ContinuousOn P (Icc a b) :=
    hWcont.mul hM.continuous.continuousOn
  have hPderiv : ∀ t ∈ Ioo a b, HasDerivAt P (P' t) t := by
    intro t ht
    have htIcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    exact HasDerivAt.mul (hW t htIcc) ((hM.differentiable (by norm_num) t).hasDerivAt)
  have hPint : IntervalIntegrable P' volume a b := by
    change IntervalIntegrable
      (fun t => dW t * mass t + W t * deriv mass t) volume a b
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((hdW.mul hM.continuous.continuousOn).add
      (hWcont.mul hdM)).congr (fun t ht => rfl)
  have hP := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hPcont hPderiv hPint
  have hpoint' : ∀ t ∈ Icc a b,
      W t * dissipation t - P' t ≤ W t * source t - dW t * mass t := by
    intro t ht
    have hmul := mul_le_mul_of_nonneg_left (hpoint t ht) (hW0 t ht)
    dsimp only [P']
    linarith
  have hleft : ContinuousOn (fun t => W t * dissipation t - P' t) (Icc a b) :=
    (hWcont.mul hdiss).sub ((hdW.mul hM.continuous.continuousOn).add (hWcont.mul hdM))
  have hright : ContinuousOn (fun t => W t * source t - dW t * mass t) (Icc a b) :=
    (hWcont.mul hsource).sub (hdW.mul hM.continuous.continuousOn)
  have hleftInt : IntervalIntegrable (fun t => W t * dissipation t - P' t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hleft
  have hrightInt : IntervalIntegrable (fun t => W t * source t - dW t * mass t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hright
  have hmono := intervalIntegral.integral_mono_on hab hleftInt hrightInt hpoint'
  have hdissInt : IntervalIntegrable (fun t => W t * dissipation t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hWcont.mul hdiss).congr (fun t ht => rfl)
  have hsourceInt : IntervalIntegrable (fun t => W t * source t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hWcont.mul hsource).congr (fun t ht => rfl)
  have hdWmassInt : IntervalIntegrable (fun t => dW t * mass t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hdW.mul hM.continuous.continuousOn).congr (fun t ht => rfl)
  rw [intervalIntegral.integral_sub hdissInt hPint,
    intervalIntegral.integral_sub hsourceInt hdWmassInt, hP] at hmono
  have hPval : P b - P a = W b * mass b - W a * mass a := by
    dsimp only [P]
  have hrhs : (∫ t in a..b, (-dW t) * mass t + W t * source t) =
      (∫ t in a..b, W t * source t) - ∫ t in a..b, dW t * mass t := by
    rw [show (fun t : ℝ => (-dW t) * mass t + W t * source t) =
        fun t => W t * source t - dW t * mass t by
      funext t
      ring]
    exact intervalIntegral.integral_sub hsourceInt hdWmassInt
  rw [hrhs]
  linarith

end Calculus
end Analysis
end DifferentialGeometry

end
