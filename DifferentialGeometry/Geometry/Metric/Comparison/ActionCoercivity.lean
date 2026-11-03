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
theorem action_ge_reference_energy_add_constant
    {g : ℝ → SmoothRiemannianMetric I M} (gRef : SmoothRiemannianMetric I M)
    {V : ℝ → M → ℝ} {γ : ℝ → M}
    {v : (t : ℝ) → TangentSpace I (γ t)} {a b c C : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Ioo a b,
      c * gRef.inner (γ t) (v t) (v t) ≤
        (g t).inner (γ t) (v t) (v t))
    (hV : ∀ t ∈ Ioo a b, C ≤ 2 * t ^ 2 * V t (γ t))
    (href : IntervalIntegrable
      (fun t : ℝ => gRef.inner (γ t) (v t) (v t)) volume a b)
    (hLag : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) * (g t).inner (γ t) (v t) (v t) +
        2 * t ^ 2 * V t (γ t)) volume a b) :
    (∫ t in a..b, (c / 2) * gRef.inner (γ t) (v t) (v t)) +
        C * (b - a) ≤
      ∫ t in a..b,
        (1 / 2 : ℝ) * (g t).inner (γ t) (v t) (v t) + 2 * t ^ 2 * V t (γ t) := by
  have href' : IntervalIntegrable
      (fun t : ℝ => (c / 2) * gRef.inner (γ t) (v t) (v t)) volume a b :=
    href.const_mul (c / 2)
  have hmono :
      (∫ t in a..b,
          (c / 2) * gRef.inner (γ t) (v t) (v t) + C) ≤
        ∫ t in a..b,
          (1 / 2 : ℝ) * (g t).inner (γ t) (v t) (v t) + 2 * t ^ 2 * V t (γ t) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab
      (href'.add intervalIntegrable_const) hLag ?_
    intro t ht
    have hkin : (c / 2) * gRef.inner (γ t) (v t) (v t) ≤
        (1 / 2 : ℝ) * (g t).inner (γ t) (v t) (v t) := by
      calc
        (c / 2) * gRef.inner (γ t) (v t) (v t) =
            (1 / 2 : ℝ) * (c * gRef.inner (γ t) (v t) (v t)) := by ring
        _ ≤ (1 / 2 : ℝ) * (g t).inner (γ t) (v t) (v t) :=
          mul_le_mul_of_nonneg_left (hg t ht) (by norm_num)
    have hpot := hV t ht
    linarith only [hkin, hpot]
  rw [intervalIntegral.integral_add href' intervalIntegrable_const,
    intervalIntegral.integral_const] at hmono
  simpa only [smul_eq_mul, mul_comm] using hmono

end DifferentialGeometry.Geometry.Metric
