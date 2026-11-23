module

public import DifferentialGeometry.Analysis.Calculus.SqrtLipschitz
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalComparison
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalSaturation
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse

theorem slim_plateau_inside_comparison_ball {Δ : ℝ} (hΔ : 0 < Δ) :
    Real.sqrt ((8 * (100000 * Δ) + Δ / 100) ^ 2 + (1000 * Δ) ^ 2) + Δ / 100 <
      81 / 100 * (1000000 * Δ) := by
  have hA : 0 ≤ 8 * (100000 * Δ) + Δ / 100 := by positivity
  have hB : 0 ≤ 1000 * Δ := by positivity
  have h := DifferentialGeometry.MetricGeometry.sqrt_sq_add_sq_le
    (A := 8 * (100000 * Δ) + Δ / 100) (B := 1000 * Δ) (A' := 0) (B' := 0)
  rw [sub_zero, sub_zero, abs_of_nonneg hA, abs_of_nonneg hB,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_zero, zero_add] at h
  linarith

theorem slim_model_support_inside {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    Real.sqrt ((9 * (100000 * Δ) + 1) ^ 2 + (1000 * Δ) ^ 2) + Δ / 100 <
      91 / 100 * (1000000 * Δ) := by
  have hA : 0 ≤ 9 * (100000 * Δ) + 1 := by positivity
  have hB : 0 ≤ 1000 * Δ := by positivity
  have h := DifferentialGeometry.MetricGeometry.sqrt_sq_add_sq_le
    (A := 9 * (100000 * Δ) + 1) (B := 1000 * Δ) (A' := 0) (B' := 0)
  rw [sub_zero, sub_zero, abs_of_nonneg hA, abs_of_nonneg hB,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_zero, zero_add] at h
  linarith

end DifferentialGeometry.Geometry.Collapse
