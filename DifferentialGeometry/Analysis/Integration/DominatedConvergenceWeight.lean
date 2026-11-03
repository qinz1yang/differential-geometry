module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_integral_mul_of_bounded_tendsto_ae
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} {w : ℝ → X → ℝ}
    (hwm : ∀ ε, Measurable (w ε))
    (hwb : ∀ ε, ∀ᵐ x ∂μ, 0 ≤ w ε x ∧ w ε x ≤ 1)
    (hwt : ∀ᵐ x ∂μ, Tendsto (fun ε => w ε x) (𝓝 0) (𝓝 (if a x = 0 then 0 else 1)))
    (hb : Integrable b μ) :
    Tendsto (fun ε => ∫ x, w ε x * b x ∂μ) (𝓝 0)
      (𝓝 (∫ x, if a x = 0 then 0 else b x ∂μ)) := by
  have hD := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝 (0 : ℝ))
    (F := fun ε x => w ε x * b x)
    (f := fun x => (if a x = 0 then (0 : ℝ) else 1) * b x)
    (fun x => ‖b x‖)
    (Eventually.of_forall fun ε => (hwm ε).aestronglyMeasurable.mul hb.aestronglyMeasurable)
    (Eventually.of_forall fun ε => by
      filter_upwards [hwb ε] with x hx
      rw [norm_mul, Real.norm_of_nonneg hx.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2)
    hb.norm
    (by
      filter_upwards [hwt] with x hx
      simpa only [ite_mul, zero_mul, one_mul] using hx.mul_const (b x))
  have hEq : (∫ x, (if a x = 0 then (0 : ℝ) else 1) * b x ∂μ) =
      ∫ x, if a x = 0 then 0 else b x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : a x = 0 <;> simp [h]
  rwa [hEq] at hD

end DifferentialGeometry.Analysis
