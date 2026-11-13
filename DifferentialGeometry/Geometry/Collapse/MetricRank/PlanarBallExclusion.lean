module

public import DifferentialGeometry.Geometry.Metric.Approximation.PlanarExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem not_hasEuclideanSplitting_ge_three_of_planar_ball {X : Type u} [MetricSpace X]
    {p : X} {β εm : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100)
    (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ εm)
    {n : ℕ} (hn : 3 ≤ n) : ¬ HasEuclideanSplitting.{u, v} p n β := by
  rintro ⟨Y, mY, q, hne⟩
  exact DifferentialGeometry.MetricGeometry.not_splitting_ge_three_of_planar_ball hβ hεm π hπ hn q hne

theorem not_three_of_planar_ball {X : Type u} [MetricSpace X] {p : X} {β₃ εm : ℝ}
    (hβ : β₃ ≤ 3 / 20) (hεm : εm ≤ 1 / 100) (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ εm) :
    ¬ HasEuclideanSplitting.{u, v} p 3 β₃ :=
  not_hasEuclideanSplitting_ge_three_of_planar_ball hβ hεm π hπ le_rfl

theorem euclidean_plane_not_splitting_three :
    ¬ HasEuclideanSplitting.{0, 0} (0 : EuclideanSpace ℝ (Fin 2)) 3 (3 / 20) :=
  not_three_of_planar_ball (εm := 0) le_rfl (by norm_num) id
    (fun x _ y _ => by simp [dist_eq_norm])

theorem euclidean_plane_not_splitting_seven :
    ¬ HasEuclideanSplitting.{0, 0} (0 : EuclideanSpace ℝ (Fin 2)) 7 (1 / 10) :=
  not_hasEuclideanSplitting_ge_three_of_planar_ball (εm := 0) (by norm_num) (by norm_num) id
    (fun x _ y _ => by simp [dist_eq_norm]) (by norm_num)

end DifferentialGeometry.MetricGeometry
