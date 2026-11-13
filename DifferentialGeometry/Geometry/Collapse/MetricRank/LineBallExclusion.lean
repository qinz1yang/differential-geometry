module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Rank.LineExclusion

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem not_hasEuclideanSplitting_ge_two_of_line_ball {X : Type u} [MetricSpace X] {p : X}
    {β εm : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → ℝ)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - |π x - π y|)| ≤ εm)
    {n : ℕ} (hn : 2 ≤ n) : ¬ HasEuclideanSplitting.{u, v} p n β := by
  rintro ⟨Y, mY, q, hne⟩
  exact DifferentialGeometry.MetricGeometry.not_splitting_ge_two_of_line_ball hβ hεm π hπ hn q hne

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
