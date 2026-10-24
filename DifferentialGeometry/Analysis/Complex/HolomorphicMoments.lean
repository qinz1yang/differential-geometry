import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.TaylorSeries
import DifferentialGeometry.Analysis.Fourier.PeriodicVariations
import DifferentialGeometry.Analysis.Integration.PolarDisk
import DifferentialGeometry.Analysis.Complex.RadialMoments

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate NNReal

namespace DifferentialGeometry.Analysis

theorem integral_circleMap_mul_pow_eq_zero {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (k : ℕ) :
    (∫ θ in 0..2 * Real.pi, h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (k + 1)) = 0 := by
  exact DifferentialGeometry.Analysis.Complex.integral_circleMap_mul_pow_eq_zero hr hf k

theorem integral_circleMap_mul_conj_pow {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in 0..2 * Real.pi, h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n) =
      (2 * (Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  exact DifferentialGeometry.Analysis.Complex.integral_circleMap_mul_conj_pow hr hf n

theorem integral_re_circleMap_mul_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in 0..2 * Real.pi,
      (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
        conj (circleMap 0 1 θ) ^ (n + 2)) =
      ((Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  exact DifferentialGeometry.Analysis.Complex.integral_re_circleMap_mul_sq_mul_conj_pow hr hf n

theorem setIntegral_re_circleMap_mul_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
        conj (circleMap 0 1 θ) ^ (n + 2)) =
      ((Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  exact DifferentialGeometry.Analysis.Complex.setIntegral_re_circleMap_mul_sq_mul_conj_pow hr hf n

theorem setIntegral_re_circleMap_exp_arg_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (((h (circleMap 0 r θ) *
        Complex.exp ((Complex.arg (circleMap 0 r θ) : ℂ) * Complex.I) ^ 2).re : ℝ) : ℂ) *
        conj (Complex.exp ((Complex.arg (circleMap 0 r θ) : ℂ) * Complex.I)) ^ (n + 2)) =
      (((Real.pi : ℂ) / (n.factorial : ℂ)) * iteratedDeriv n h 0) * (r : ℂ) ^ n := by
  exact DifferentialGeometry.Analysis.Complex.setIntegral_re_circleMap_exp_arg_sq_mul_conj_pow hr hf n

theorem integral_re_holomorphic_radial_moment
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hi : IntegrableOn h (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    (∫ z in Metric.ball (0 : ℂ) 1,
      (((h z * Complex.exp ((Complex.arg z : ℂ) * Complex.I) ^ 2).re : ℝ) : ℂ) *
        conj (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) ^ (n + 2)) =
      (((Real.pi : ℂ) / (n.factorial : ℂ)) * iteratedDeriv n h 0) / ((n : ℂ) + 2) := by
  exact DifferentialGeometry.Analysis.Complex.integral_re_holomorphic_radial_moment hh hi n

theorem eq_zero_on_unit_disk_of_holomorphic_radial_variations
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hi : IntegrableOn h (Metric.ball (0 : ℂ) 1))
    (hvariation : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      (∫ z in Metric.ball (0 : ℂ) 1, deriv ψ (Complex.arg z / (2 * Real.pi)) *
        (h z * Complex.exp ((Complex.arg z : ℂ) * Complex.I) ^ 2).re) = 0) :
    EqOn h 0 (Metric.ball (0 : ℂ) 1) := by
  exact DifferentialGeometry.Analysis.Complex.eq_zero_on_unit_disk_of_holomorphic_radial_variations hh hi hvariation

end DifferentialGeometry.Analysis

end
