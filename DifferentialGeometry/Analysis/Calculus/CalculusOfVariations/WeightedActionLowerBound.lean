module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Analysis.Integration.Integral.Comparison

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem intervalIntegral_ge_of_weighted_potential_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ → E) (V : ℝ → E → ℝ) {a b B : ℝ} (hab : a ≤ b)
    (hV : ∀ t ∈ Ioo a b, ∀ x, -B ≤ V t x)
    (hint : IntervalIntegrable
      (fun t => (1 / 2 : ℝ) * inner ℝ (deriv α t) (deriv α t) + 2 * t ^ 2 * V t (α t))
      volume a b) :
    -(2 * B / 3) * (b ^ 3 - a ^ 3) ≤
      ∫ t in a..b, ((1 / 2 : ℝ) * inner ℝ (deriv α t) (deriv α t) + 2 * t ^ 2 * V t (α t)) := by
  have h := intervalIntegral.integral_ge_of_mul_sq_le hab hint (C := -(2 * B))
    (fun t ht => ?_)
  · simpa only [neg_div, neg_mul] using h
  · have hkinInner : 0 ≤ inner ℝ (deriv α t) (deriv α t) := by
      simpa only [real_inner_eq_re_inner] using real_inner_self_nonneg (x := deriv α t)
    have hkin : 0 ≤ (1 / 2 : ℝ) * inner ℝ (deriv α t) (deriv α t) :=
      mul_nonneg (by norm_num) hkinInner
    have hpot := mul_le_mul_of_nonneg_left (hV t ht (α t)) (by positivity : 0 ≤ 2 * t ^ 2)
    nlinarith

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

theorem intervalIntegral_ge_of_weighted_density_lower_bound
    {K V : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hK : ∀ t ∈ Ioo a b, 0 ≤ K t)
    (hV : ∀ t ∈ Ioo a b, -B ≤ V t)
    (hint : IntervalIntegrable (fun t => K t + 2 * t ^ 2 * V t) volume a b) :
    -(2 * B / 3) * (b ^ 3 - a ^ 3) ≤
      ∫ t in a..b, (K t + 2 * t ^ 2 * V t) := by
  have h := intervalIntegral.integral_ge_of_mul_sq_le hab hint (C := -(2 * B))
    (fun t ht => ?_)
  · simpa only [neg_div, neg_mul] using h
  · have hKt := hK t ht
    have hVt := mul_le_mul_of_nonneg_left (hV t ht) (by positivity : 0 ≤ 2 * t ^ 2)
    nlinarith

end DifferentialGeometry.Analysis
