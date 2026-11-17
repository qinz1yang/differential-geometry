module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Integral.Measure

theorem lintegral_exp_neg_Ioi (a : ℝ) :
    (∫⁻ r : ℝ in Ioi a, ENNReal.ofReal (Real.exp (-r))) =
      ENNReal.ofReal (Real.exp (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
    (Filter.Eventually.of_forall (fun r => (Real.exp_pos (-r)).le)),
    integral_exp_neg_Ioi]

theorem lintegral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (∫⁻ r : ℝ in Ioi a, ENNReal.ofReal (Real.exp (-c * r))) =
      ENNReal.ofReal (Real.exp (-c * a) / c) := by
  have hn : -c < 0 := neg_neg_of_pos hc
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hn a)
    (Filter.Eventually.of_forall (fun r => (Real.exp_pos (-c * r)).le)),
    integral_exp_mul_Ioi hn]
  simp

theorem lintegral_exp_neg_halfLine_tail {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ r : ℝ in Ioi a, ENNReal.ofReal (Real.exp (-r))
      ∂((volume : Measure ℝ).restrict (Ici 0))) =
      ENNReal.ofReal (Real.exp (-a)) := by
  rw [Measure.restrict_restrict_of_subset (show Ioi a ⊆ Ici (0 : ℝ) from fun _ hr => ha.trans hr.le)]
  exact lintegral_exp_neg_Ioi a

theorem lintegral_exp_neg_halfLine_closed_tail {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ r : ℝ in Ici a, ENNReal.ofReal (Real.exp (-r))
      ∂((volume : Measure ℝ).restrict (Ici 0))) =
      ENNReal.ofReal (Real.exp (-a)) := by
  rw [← restrict_Ioi_eq_restrict_Ici
    (μ := (volume : Measure ℝ).restrict (Ici 0)) (a := a)]
  exact lintegral_exp_neg_halfLine_tail ha


theorem lintegral_exp_neg_sq_div_four :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(t ^ 2 / 4))) ∂(volume : Measure ℝ) =
      ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (f := fun t : ℝ => Real.exp (-(t ^ 2 / 4)))]
  · rw [show (∫ t : ℝ, Real.exp (-(t ^ 2 / 4))) = 2 * Real.sqrt Real.pi by
      rw [show (∫ t : ℝ, Real.exp (-(t ^ 2 / 4))) =
          ∫ t : ℝ, Real.exp (-(1 / 4) * t ^ 2) by
        apply integral_congr_ae
        filter_upwards with t
        rw [show -(t ^ 2 / 4) = -(1 / 4) * t ^ 2 by ring]]
      rw [integral_gaussian]
      rw [show Real.pi / (1 / 4) = 4 * Real.pi by ring]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
        norm_num]]
  · exact (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).congr
      (Filter.Eventually.of_forall (fun t => congrArg Real.exp (by ring)))
  · exact Filter.Eventually.of_forall (fun t => Real.exp_nonneg _)

end DifferentialGeometry.Integral.Measure
