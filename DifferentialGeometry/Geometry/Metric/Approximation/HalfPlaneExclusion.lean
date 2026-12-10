module

public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Rank.VertexConfigurations

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v

theorem not_splitting_ge_two_at_halfplane_boundary_of_norm_le {X : Type*} [MetricSpace X]
    {p : X} {β εm : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100)
    (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ εm)
    (hH : ∀ x ∈ Metric.ball p 6, 0 ≤ π x 1) (hp : ‖π p‖ ≤ 1 / 20)
    {n : ℕ} (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y] (q : Y) :
    ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β) := by
  rintro ⟨f⟩
  obtain ⟨w, hw0, hwd⟩ := DifferentialGeometry.Geometry.Metric.Rank.exists_regular_triangle hn 5
  have hnorm : ∀ i, ‖w i‖ ≤ 5 := fun i => by
    have := hw0 i
    nlinarith [norm_nonneg (w i)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hside : ∀ i j, i ≠ j → ‖w i - w j‖ = 5 * Real.sqrt 3 := fun i j hij => by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hwd i j hij]
    nlinarith
  obtain ⟨z, hsrc, hz, hzp⟩ := Rank.exists_images_of_vertices_with_sources hβ f π
    (fun x hx y hy => by rw [dist_eq_norm]; exact hπ x hx y hy) w hnorm
  refine DifferentialGeometry.Geometry.Metric.Approximation.not_three_in_upper_halfplane (R := 551 / 100) (ρ := 5 * Real.sqrt 3 - 19 / 25)
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3])
    DifferentialGeometry.Geometry.Metric.Approximation.halfplane_numbers_sq z (fun i => ?_) (fun i => ?_) (fun i j hij => ?_)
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
    ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β) := by
  refine DifferentialGeometry.Geometry.Metric.Approximation.not_splitting_ge_two_at_halfplane_boundary_of_norm_le hβ hεm π hπ hH ?_ hn q
  have hsq := DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two (π p)
  rw [hp0, hp1] at hsq
  nlinarith [norm_nonneg (π p)]

theorem not_hasEuclideanSplitting_ge_two_at_halfplane_boundary {X : Type u} [MetricSpace X]
    {p : X} {β εm h : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100)
    (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ εm)
    (hH : ∀ x ∈ Metric.ball p 6, 0 ≤ π x 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (hp0 : π p 0 = 0) (hp1 : π p 1 = h) {n : ℕ} (hn : 2 ≤ n) :
    ¬ SplittingRank.HasEuclideanSplitting.{u, v} p n β := by
  rintro ⟨Y, mY, q, hne⟩
  exact not_splitting_ge_two_at_halfplane_boundary hβ hεm π hπ hH hh0 hh1 hp0 hp1 hn q hne

theorem halfplane_boundary_point_not_splitting_two :
    ¬ SplittingRank.HasEuclideanSplitting.{0, 0}
      (⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ :
        {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}) 2 (3 / 20) := by
  refine not_hasEuclideanSplitting_ge_two_at_halfplane_boundary (εm := 0) (h := 1 / 50)
    le_rfl (by norm_num) (fun x => x.1) (fun x _ y _ => ?_) (fun x _ => x.2) (by norm_num)
    (by norm_num) (by simp) (by simp) le_rfl
  rw [Subtype.dist_eq, dist_eq_norm]
  simp

theorem halfplane_boundary_point_not_splitting_three :
    ¬ SplittingRank.HasEuclideanSplitting.{0, 0}
      (⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ :
        {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}) 3 (3 / 20) := by
  refine not_hasEuclideanSplitting_ge_two_at_halfplane_boundary (εm := 0) (h := 1 / 50)
    le_rfl (by norm_num) (fun x => x.1) (fun x _ y _ => ?_) (fun x _ => x.2) (by norm_num)
    (by norm_num) (by simp) (by simp) (by norm_num)
  rw [Subtype.dist_eq, dist_eq_norm]
  simp

end DifferentialGeometry.Geometry.Metric.Approximation
