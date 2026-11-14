module

public import DifferentialGeometry.Geometry.Collapse.TorusModel.NoEdgeOfSplitting
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem not_isEdgePoint_sup_plane {Δ b s : ℝ} (hb : b ≤ 1 / 200) (hs : s ≤ 1 / 200) :
    ¬ isEdgePoint.{0, v} ((0, 0) : ℝ × ℝ) Δ b s := by
  intro he
  have hb6 : b ≤ 1 / 6 := by linarith
  have hs7 : s ≤ 1 / 7 := by linarith
  obtain ⟨hb0, hs0, -⟩ := exists_halfPlane_map_of_isEdgePoint hb6 hs7 he
  refine not_isEdgePoint_of_three_points (x₁ := ((1, 0) : ℝ × ℝ)) (x₂ := ((-1, 1) : ℝ × ℝ))
    (x₃ := ((-1, -1) : ℝ × ℝ)) (r := 1) (D := 2) hb6 hs7 (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    (by linarith) ?_ he
  · simp [Prod.dist_eq]
  · simp [Prod.dist_eq]
  · simp [Prod.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · nlinarith [hb0, hs0]

end DifferentialGeometry.MetricGeometry
