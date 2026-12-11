module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Analysis.Integration.Integral.Comparison
public import DifferentialGeometry.Geometry.Metric.Comparison.CurveEnergy

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.CurveEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem intervalIntegral_energy_add_potential_le
    (g : SmoothRiemannianMetric I M) (h : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → M → ℝ) (alpha : ℝ → M) {a b L C : ℝ} (hab : a ≤ b)
    (hmetric : ∀ t ∈ Ioo a b,
      (h t).inner (alpha t) (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ)) ≤
        L * g.inner (alpha t) (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ)))
    (hpot : ∀ t ∈ Ioo a b, V t (alpha t) ≤ C)
    (href : IntervalIntegrable (fun t =>
      g.inner (alpha t) (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ))) volume a b)
    (hint : IntervalIntegrable (fun t =>
      (1 / 2) * (h t).inner (alpha t) (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ)) + 2 * t ^ 2 * V t (alpha t)) volume a b) :
    (∫ t in a..b,
      (1 / 2) * (h t).inner (alpha t) (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ)) + 2 * t ^ 2 * V t (alpha t)) ≤
      L / 2 * Comparison.curveEnergy g alpha a b + (2 * C / 3) * (b ^ 3 - a ^ 3) := by
  have hi := (href.const_mul (L / 2)).sub hint
  have hlow := intervalIntegral.integral_ge_of_mul_sq_le hab hi (C := -(2 * C)) (fun t ht => ?_)
  · rw [intervalIntegral.integral_sub (href.const_mul (L / 2)) hint,
      intervalIntegral.integral_const_mul] at hlow
    change -(2 * C) / 3 * (b ^ 3 - a ^ 3) ≤
      L / 2 * Comparison.curveEnergy g alpha a b -
        (∫ t in a..b,
          (1 / 2) * (h t).inner (alpha t) (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I alpha t (1 : ℝ)) + 2 * t ^ 2 * V t (alpha t)) at hlow
    linarith
  have hm := hmetric t ht
  have hs := mul_le_mul_of_nonneg_left (hpot t ht) (by positivity : 0 ≤ 2 * t ^ 2)
  nlinarith

end DifferentialGeometry.Geometry.Metric.CurveEnergy
