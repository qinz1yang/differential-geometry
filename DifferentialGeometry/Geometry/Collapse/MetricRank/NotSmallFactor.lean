module

public import DifferentialGeometry.Geometry.Metric.Approximation.SmallFactorExclusion
public import DifferentialGeometry.Geometry.Metric.Rank.LineThreePoints
public import DifferentialGeometry.Geometry.Metric.Rank.VertexConfigurations

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe w

theorem not_small_factor_of_edge_numbers {X : Type*} [MetricSpace X] {p : X} {β Δ κ : ℝ}
    (hΔ : 1 ≤ Δ) (hκ : κ ≤ 1) (x : Fin 3 → X) (hx : ∀ i, x i ∈ Metric.ball p β⁻¹)
    (hd : ∀ i j, i ≠ j → |dist (x i) (x j) - 4 * (1000 * Δ + 1)| ≤ κ) :
    ¬ ∃ (Z : Type w) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (Set.univ : Set Z) ∧ Metric.diam (Set.univ : Set Z) < 1000 * Δ ∧
      Nonempty (KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), z)) β) := by
  rintro ⟨Z, mZ, z, hb, hdiam, hf⟩
  have hβ1 := hf.some.error_lt_one
  exact not_small_factor_of_three_points x hx hd (by linarith) ⟨Z, mZ, z, hb, hdiam, hf⟩

theorem euclidean_plane_no_small_factor :
    ¬ ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (Set.univ : Set Z) ∧ Metric.diam (Set.univ : Set Z) < 1 ∧
      Nonempty (KleinerLottApprox (0 : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ((0 : ℝ), z)) (3 / 20)) := by
  obtain ⟨w, hw0, hwd⟩ := DifferentialGeometry.MetricGeometry.exists_regular_triangle (n := 2) le_rfl (Real.sqrt (25 / 3))
  have hr : Real.sqrt (25 / 3) ^ 2 = 25 / 3 := Real.sq_sqrt (by norm_num)
  refine not_small_factor_of_three_points (D := 1) (κ := 0) (s := 5) w (fun i => ?_)
    (fun i j hij => ?_) (by norm_num)
  · have h := hw0 i
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
    nlinarith [norm_nonneg (w i)]
  · have h := hwd i j hij
    rw [dist_eq_norm]
    have : ‖w i - w j‖ = 5 := by nlinarith [norm_nonneg (w i - w j)]
    rw [this]
    norm_num

end DifferentialGeometry.MetricGeometry
