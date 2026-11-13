module

public import DifferentialGeometry.Geometry.Metric.Rank.PlanarObstruction

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

theorem inner_pos_of_dist_bounds {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (hab : b ^ 2 < 2 * a ^ 2) {x y z : V} (hxy : a ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b)
    (hxz : a ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ b) (hyz : a ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ b)
    (ha : 0 < a) : 0 < inner ℝ (y - x) (z - x) := by
  have h := norm_sub_sq_real (y - x) (z - x)
  rw [sub_sub_sub_cancel_right] at h
  have h1 : a ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ ha.le hxy.1 2
  have h2 : a ^ 2 ≤ ‖z - x‖ ^ 2 := pow_le_pow_left₀ ha.le hxz.1 2
  have h3 : ‖y - z‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyz.2 2
  nlinarith

theorem not_four_points_plane_ratio {a b : ℝ} (ha : 0 < a) (hab : b ^ 2 < 2 * a ^ 2)
    (z : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hz : ∀ i j, i ≠ j → a ≤ dist (z i) (z j) ∧ dist (z i) (z j) ≤ b) : False := by
  refine DifferentialGeometry.MetricGeometry.not_acute_four_points_plane z (fun i j k hij hik hjk => ?_)
  have h1 := hz j i hij.symm
  have h2 := hz k i hik.symm
  have h3 := hz j k hjk
  rw [dist_eq_norm] at h1 h2 h3
  exact DifferentialGeometry.MetricGeometry.inner_pos_of_dist_bounds hab h1 h2 h3 ha

theorem not_four_points_plane_five {e : ℝ} (he : e ≤ 19 / 25)
    (z : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hz : ∀ i j, i ≠ j → 5 - e ≤ dist (z i) (z j) ∧ dist (z i) (z j) ≤ 5 + e) : False := by
  have h01 := hz 0 1 (by decide)
  have he0 : 0 ≤ e := by linarith [h01.1, h01.2]
  refine DifferentialGeometry.MetricGeometry.not_four_points_plane_ratio (a := 5 - e) (b := 5 + e) (by linarith) ?_ z hz
  nlinarith

end DifferentialGeometry.MetricGeometry
