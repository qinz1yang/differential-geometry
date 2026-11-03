module

public import DifferentialGeometry.Geometry.Collapse.MetricRank.KleinerLottVertexImages
public import DifferentialGeometry.Geometry.Collapse.MetricRank.LineThreePoints
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem not_splitting_ge_two_of_line_ball {X : Type*} [MetricSpace X] {p : X} {β εm : ℝ}
    (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm)
    {n : ℕ} (hn : 2 ≤ n) {Y : Type*} [MetricSpace Y] (q : Y) :
    ¬ Nonempty (KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β) := by
  rintro ⟨f⟩
  obtain ⟨w, hw0, hwd⟩ := exists_regular_triangle hn (Real.sqrt (25 / 3))
  have hr : Real.sqrt (25 / 3) ^ 2 = 25 / 3 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ i, ‖w i‖ ≤ 5 := fun i => by
    have := hw0 i
    nlinarith [norm_nonneg (w i)]
  have hside : ∀ i j, i ≠ j → ‖w i - w j‖ = 5 := fun i j hij => by
    have := hwd i j hij
    nlinarith [norm_nonneg (w i - w j)]
  obtain ⟨z, hz, -⟩ := exists_images_of_vertices hβ f π
    (fun x hx y hy => by rw [Real.dist_eq]; exact hπ x hx y hy) w hnorm
  refine not_three_points_on_line_family (s := 5) (e := 19 / 25)
    (five_add_lt_two_mul_five_sub le_rfl) z (fun i j hij => ?_)
  have h := hz i j
  rw [hside i j hij, abs_lt] at h
  rw [← Real.dist_eq]
  constructor <;> linarith [h.1, h.2]

theorem not_hasEuclideanSplitting_ge_two_of_line_ball {X : Type u} [MetricSpace X] {p : X}
    {β εm : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm)
    {n : ℕ} (hn : 2 ≤ n) : ¬ HasEuclideanSplitting.{u, v} p n β := by
  rintro ⟨Y, mY, q, hne⟩
  exact not_splitting_ge_two_of_line_ball hβ hεm π hπ hn q hne

theorem not_two_of_line_ball {X : Type u} [MetricSpace X] {p : X} {β₂ εm : ℝ}
    (hβ : β₂ ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm) :
    ¬ HasEuclideanSplitting.{u, v} p 2 β₂ :=
  not_hasEuclideanSplitting_ge_two_of_line_ball hβ hεm π hπ le_rfl

theorem not_three_of_line_ball {X : Type u} [MetricSpace X] {p : X} {β₃ εm : ℝ}
    (hβ : β₃ ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm) :
    ¬ HasEuclideanSplitting.{u, v} p 3 β₃ :=
  not_hasEuclideanSplitting_ge_two_of_line_ball hβ hεm π hπ (by norm_num)

theorem real_line_not_splitting_two : ¬ HasEuclideanSplitting.{0, 0} (0 : ℝ) 2 (3 / 20) :=
  not_two_of_line_ball (εm := 0) le_rfl (by norm_num) id
    (fun x _ y _ => by simp [Real.dist_eq])

theorem real_line_not_splitting_three :
    ¬ HasEuclideanSplitting.{0, 0} (0 : ℝ) 3 (3 / 20) :=
  not_three_of_line_ball (εm := 0) le_rfl (by norm_num) id
    (fun x _ y _ => by simp [Real.dist_eq])

end DifferentialGeometry.MetricGeometry
