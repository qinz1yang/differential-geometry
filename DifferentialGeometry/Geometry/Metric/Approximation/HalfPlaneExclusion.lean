module

public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Rank.VertexConfigurations

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem not_splitting_ge_two_at_halfplane_boundary_of_norm_le {X : Type*} [MetricSpace X]
    {p : X} {β εm : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100)
    (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ εm)
    (hH : ∀ x ∈ Metric.ball p 6, 0 ≤ π x 1) (hp : ‖π p‖ ≤ 1 / 20)
    {n : ℕ} (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y] (q : Y) :
    ¬ Nonempty (KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β) := by
  rintro ⟨f⟩
  obtain ⟨w, hw0, hwd⟩ := DifferentialGeometry.MetricGeometry.exists_regular_triangle hn 5
  have hnorm : ∀ i, ‖w i‖ ≤ 5 := fun i => by
    have := hw0 i
    nlinarith [norm_nonneg (w i)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hside : ∀ i j, i ≠ j → ‖w i - w j‖ = 5 * Real.sqrt 3 := fun i j hij => by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hwd i j hij]
    nlinarith
  obtain ⟨z, hsrc, hz, hzp⟩ := exists_images_of_vertices_with_sources hβ f π
    (fun x hx y hy => by rw [dist_eq_norm]; exact hπ x hx y hy) w hnorm
  refine DifferentialGeometry.MetricGeometry.not_three_in_upper_halfplane (R := 551 / 100) (ρ := 5 * Real.sqrt 3 - 19 / 25)
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3])
    DifferentialGeometry.MetricGeometry.halfplane_numbers_sq z (fun i => ?_) (fun i => ?_) (fun i j hij => ?_)
  · obtain ⟨x, hx, hzx⟩ := hsrc i
    rw [hzx]
    exact hH x hx
  · have h := hzp i
    rw [dist_eq_norm] at h
    have hw := hnorm i
    calc ‖z i‖ = ‖(z i - π p) + π p‖ := by rw [sub_add_cancel]
      _ ≤ ‖z i - π p‖ + ‖π p‖ := norm_add_le _ _
      _ ≤ 551 / 100 := by linarith
  · have h := hz i j
    rw [dist_eq_norm, hside i j hij, abs_lt] at h
    linarith [h.1, h.2]

theorem not_splitting_ge_two_at_halfplane_boundary {X : Type*} [MetricSpace X] {p : X}
    {β εm h : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ εm)
    (hH : ∀ x ∈ Metric.ball p 6, 0 ≤ π x 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (hp0 : π p 0 = 0) (hp1 : π p 1 = h)
    {n : ℕ} (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y] (q : Y) :
    ¬ Nonempty (KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β) := by
  refine DifferentialGeometry.MetricGeometry.not_splitting_ge_two_at_halfplane_boundary_of_norm_le hβ hεm π hπ hH ?_ hn q
  have hsq := DifferentialGeometry.MetricGeometry.norm_sq_fin_two (π p)
  rw [hp0, hp1] at hsq
  nlinarith [norm_nonneg (π p)]

end DifferentialGeometry.MetricGeometry
