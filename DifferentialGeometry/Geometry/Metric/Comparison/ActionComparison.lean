module

public import DifferentialGeometry.Geometry.Metric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem action_le_mul_add_of_metric_le_of_potential_le
    {g₁ g₂ : ℝ → SmoothRiemannianMetric I M} {V₁ V₂ : ℝ → M → ℝ}
    {γ : ℝ → M} {v : (t : ℝ) → TangentSpace I (γ t)} {lam : ℝ → ℝ}
    {a b A C : ℝ} (hab : a ≤ b) (hlam : ∀ t ∈ Icc a b, 0 ≤ lam t)
    (hg : ∀ t ∈ Icc a b,
      (g₁ t).inner (γ t) (v t) (v t) ≤
        A * (g₂ t).inner (γ t) (v t) (v t))
    (hV : ∀ t ∈ Icc a b, V₁ t (γ t) ≤ A * V₂ t (γ t) + C)
    (h₁ : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) * (g₁ t).inner (γ t) (v t) (v t) +
        lam t * V₁ t (γ t)) volume a b)
    (h₂ : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) * (g₂ t).inner (γ t) (v t) (v t) +
        lam t * V₂ t (γ t)) volume a b)
    (hintLam : IntervalIntegrable lam volume a b) :
    (∫ t in a..b,
        (1 / 2 : ℝ) * (g₁ t).inner (γ t) (v t) (v t) + lam t * V₁ t (γ t)) ≤
      A * (∫ t in a..b,
        (1 / 2 : ℝ) * (g₂ t).inner (γ t) (v t) (v t) + lam t * V₂ t (γ t)) +
        C * ∫ t in a..b, lam t := by
  have hpoint : ∀ t ∈ Icc a b,
      (1 / 2 : ℝ) * (g₁ t).inner (γ t) (v t) (v t) + lam t * V₁ t (γ t) ≤
        A * ((1 / 2 : ℝ) * (g₂ t).inner (γ t) (v t) (v t) +
          lam t * V₂ t (γ t)) + C * lam t := by
    intro t ht
    have hhalf : (1 / 2 : ℝ) * (g₁ t).inner (γ t) (v t) (v t) ≤
        (1 / 2 : ℝ) * (A * (g₂ t).inner (γ t) (v t) (v t)) :=
      mul_le_mul_of_nonneg_left (hg t ht) (by norm_num)
    have hpot : lam t * V₁ t (γ t) ≤ lam t * (A * V₂ t (γ t) + C) :=
      mul_le_mul_of_nonneg_left (hV t ht) (hlam t ht)
    nlinarith only [hhalf, hpot]
  have hR : IntervalIntegrable
      (fun t : ℝ => A * ((1 / 2 : ℝ) * (g₂ t).inner (γ t) (v t) (v t) +
        lam t * V₂ t (γ t)) + C * lam t) volume a b :=
    (h₂.const_mul A).add (hintLam.const_mul C)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab h₁ hR hpoint
  rw [intervalIntegral.integral_add (h₂.const_mul A) (hintLam.const_mul C),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  exact hmono

end DifferentialGeometry.Geometry.Metric
