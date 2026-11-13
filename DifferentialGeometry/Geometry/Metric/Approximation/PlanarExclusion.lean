module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Rank.PlanarFourPoints
public import DifferentialGeometry.Geometry.Metric.Rank.VertexConfigurations

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem not_splitting_ge_three_of_planar_ball {X : Type*} [MetricSpace X] {p : X}
    {β εm : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ εm)
    {n : ℕ} (hn : 3 ≤ n) {Y : Type*} [MetricSpace Y] (q : Y) :
    ¬ Nonempty (KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β) := by
  rintro ⟨f⟩
  obtain ⟨w, hw0, hwd⟩ := DifferentialGeometry.MetricGeometry.exists_regular_tetrahedron hn (Real.sqrt (25 / 8))
  have hr : Real.sqrt (25 / 8) ^ 2 = 25 / 8 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ i, ‖w i‖ ≤ 5 := fun i => by
    have := hw0 i
    nlinarith [norm_nonneg (w i)]
  have hside : ∀ i j, i ≠ j → ‖w i - w j‖ = 5 := fun i j hij => by
    have := hwd i j hij
    nlinarith [norm_nonneg (w i - w j)]
  obtain ⟨z, -, hz, -⟩ := exists_images_of_vertices_with_sources hβ f π
    (fun x hx y hy => by rw [dist_eq_norm]; exact hπ x hx y hy) w hnorm
  refine DifferentialGeometry.MetricGeometry.not_four_points_plane_five (e := 19 / 25) le_rfl z (fun i j hij => ?_)
  have h := hz i j
  rw [hside i j hij, abs_lt] at h
  constructor <;> linarith [h.1, h.2]

end DifferentialGeometry.MetricGeometry
