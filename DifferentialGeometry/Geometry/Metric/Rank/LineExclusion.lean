module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Rank.LineThreePoints
public import DifferentialGeometry.Geometry.Metric.Rank.VertexConfigurations

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Rank

universe u v

theorem not_splitting_ge_two_of_line_ball {X : Type*} [MetricSpace X] {p : X} {β εm : ℝ}
    (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm)
    {n : ℕ} (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y] (q : Y) :
    ¬ Nonempty (Approximation.KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β) := by
  rintro ⟨f⟩
  obtain ⟨w, hw0, hwd⟩ := DifferentialGeometry.Geometry.Metric.Rank.exists_regular_triangle hn (Real.sqrt (25 / 3))
  have hr : Real.sqrt (25 / 3) ^ 2 = 25 / 3 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ i, ‖w i‖ ≤ 5 := fun i => by
    have := hw0 i
    nlinarith [norm_nonneg (w i)]
  have hside : ∀ i j, i ≠ j → ‖w i - w j‖ = 5 := fun i j hij => by
    have := hwd i j hij
    nlinarith [norm_nonneg (w i - w j)]
  obtain ⟨z, -, hz, -⟩ := exists_images_of_vertices_with_sources hβ f π
    (fun x hx y hy => by rw [Real.dist_eq]; exact hπ x hx y hy) w hnorm
  have hb : ∀ i j : Fin 3, i ≠ j → 5 - 19 / 25 ≤ |z i - z j| ∧ |z i - z j| ≤ 5 + 19 / 25 := by
    intro i j hij
    have h := hz i j
    rw [hside i j hij, Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  exact not_three_points_on_line (s := 5) (e := 19 / 25) (a := z 0) (b := z 1) (c := z 2)
    (DifferentialGeometry.Geometry.Metric.Rank.five_add_lt_two_mul_five_sub le_rfl) (hb 0 1 (by decide)).1 (hb 0 1 (by decide)).2
    (hb 1 2 (by decide)).1 (hb 1 2 (by decide)).2 (hb 0 2 (by decide)).1 (hb 0 2 (by decide)).2

theorem not_hasEuclideanSplitting_ge_two_of_line_ball {X : Type u} [MetricSpace X] {p : X}
    {β εm : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm)
    {n : ℕ} (hn : 2 ≤ n) : ¬ Approximation.SplittingRank.HasEuclideanSplitting.{u, v} p n β := by
  rintro ⟨Y, mY, q, hne⟩
  exact not_splitting_ge_two_of_line_ball hβ hεm π hπ hn q hne

theorem not_two_of_line_ball {X : Type u} [MetricSpace X] {p : X} {β₂ εm : ℝ}
    (hβ : β₂ ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm) :
    ¬ Approximation.SplittingRank.HasEuclideanSplitting.{u, v} p 2 β₂ :=
  not_hasEuclideanSplitting_ge_two_of_line_ball hβ hεm π hπ le_rfl

theorem not_three_of_line_ball {X : Type u} [MetricSpace X] {p : X} {β₃ εm : ℝ}
    (hβ : β₃ ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm) :
    ¬ Approximation.SplittingRank.HasEuclideanSplitting.{u, v} p 3 β₃ :=
  not_hasEuclideanSplitting_ge_two_of_line_ball hβ hεm π hπ (by norm_num)

theorem real_line_not_splitting_two : ¬ Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} (0 : ℝ) 2 (3 / 20) :=
  not_two_of_line_ball (εm := 0) le_rfl (by norm_num) id
    (fun x _ y _ => by simp [Real.dist_eq])

theorem real_line_not_splitting_three :
    ¬ Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} (0 : ℝ) 3 (3 / 20) :=
  not_three_of_line_ball (εm := 0) le_rfl (by norm_num) id
    (fun x _ y _ => by simp [Real.dist_eq])

end DifferentialGeometry.Geometry.Metric.Rank
