module

public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.MetricGeometry

theorem real_line_edge_list_example :
    dist (0 : ℝ) 30 < 36 * 1 * 1 ∧ ball (0 : ℝ) (20 * 1 * 1) ⊆ ball (30 : ℝ) (57 * 1 * 1) := by
  have h := edge_comparison_list_edge_bounds (X := ℝ) (ρ := fun _ => (1 : ℝ)) (Λ := 0)
    (LipschitzWith.const 1) (p := 0) (z := 30) one_pos one_pos le_rfl (by norm_num)
    ⟨16, by rw [mem_closedBall, Real.dist_eq]; norm_num [abs_of_neg],
      by rw [mem_ball, Real.dist_eq]; norm_num⟩
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem real_line_two_stratum_list_example :
    ball (0 : ℝ) (10 * 1) ⊆ ball (15 : ℝ) (32 * 1) :=
  (two_stratum_list_circle_bounds (X := ℝ) (ρ := fun _ => (1 : ℝ)) (Λ := 0)
    (LipschitzWith.const 1) (p := 0) (z := 15) one_pos one_pos le_rfl (by norm_num)
    ⟨6, by rw [mem_closedBall, Real.dist_eq]; norm_num [abs_of_neg],
      by rw [mem_ball, Real.dist_eq]; norm_num⟩).2.2.2

end DifferentialGeometry.MetricGeometry
