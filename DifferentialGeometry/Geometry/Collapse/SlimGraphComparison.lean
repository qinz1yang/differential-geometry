module

public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalComparison
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalSaturation
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse

private theorem sqrt_sq_add_sq_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (A ^ 2 + B ^ 2) ≤ A + B := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem slim_plateau_inside_comparison_ball {Δ : ℝ} (hΔ : 0 < Δ) :
    Real.sqrt ((8 * (100000 * Δ) + Δ / 100) ^ 2 + (1000 * Δ) ^ 2) + Δ / 100 <
      81 / 100 * (1000000 * Δ) := by
  have := sqrt_sq_add_sq_le (A := 8 * (100000 * Δ) + Δ / 100) (B := 1000 * Δ)
    (by positivity) (by positivity)
  linarith

theorem slim_model_support_inside {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    Real.sqrt ((9 * (100000 * Δ) + 1) ^ 2 + (1000 * Δ) ^ 2) + Δ / 100 <
      91 / 100 * (1000000 * Δ) := by
  have := sqrt_sq_add_sq_le (A := 9 * (100000 * Δ) + 1) (B := 1000 * Δ)
    (by positivity) (by positivity)
  linarith

theorem slim_value_comparison {s v E θ : ℝ} (hs : s < 101 / 100) (hv0 : 0 ≤ v)
    (hv : v < θ / 100) (hE : E < θ / 100) : s * v + E + v < θ := by
  have h := mul_le_mul_of_nonneg_right hs.le hv0
  nlinarith

end DifferentialGeometry.Geometry.Collapse
