module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Approximation.ProductComparisonSplitting

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting

universe u

theorem one_withLp_prod {Y : Type u} [MetricSpace Y] (y₀ : Y) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, u} (WithLp.toLp 2 ((0 : ℝ), y₀)) 1 β := by
  refine hasEuclideanSplitting_one_of_bilipschitz_product hβ hβ1 le_rfl zero_lt_one
    (by simpa using (by positivity : (0 : ℝ) < β / 4)) id rfl
    (fun x x' _ _ => by simp) (fun y hy => ⟨y, ?_, by simpa using hβ⟩)
  have h4 : 0 ≤ β / 4 := by positivity
  linarith

end DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting
