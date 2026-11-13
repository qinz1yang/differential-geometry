module

public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem not_hasEuclideanSplitting_ge_two_at_halfplane_boundary {X : Type u} [MetricSpace X]
    {p : X} {β εm h : ℝ} (hβ : β ≤ 3 / 20) (hεm : εm ≤ 1 / 100)
    (π : X → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ εm)
    (hH : ∀ x ∈ Metric.ball p 6, 0 ≤ π x 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (hp0 : π p 0 = 0) (hp1 : π p 1 = h) {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasEuclideanSplitting.{u, v} p n β := by
  rintro ⟨Y, mY, q, hne⟩
  exact DifferentialGeometry.MetricGeometry.not_splitting_ge_two_at_halfplane_boundary hβ hεm π hπ hH hh0 hh1 hp0 hp1 hn q hne

theorem halfplane_boundary_point_not_splitting_two :
    ¬ HasEuclideanSplitting.{0, 0}
      (⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ :
        {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}) 2 (3 / 20) := by
  refine not_hasEuclideanSplitting_ge_two_at_halfplane_boundary (εm := 0) (h := 1 / 50)
    le_rfl (by norm_num) (fun x => x.1) (fun x _ y _ => ?_) (fun x _ => x.2) (by norm_num)
    (by norm_num) (by simp) (by simp) le_rfl
  rw [Subtype.dist_eq, dist_eq_norm]
  simp

theorem halfplane_boundary_point_not_splitting_three :
    ¬ HasEuclideanSplitting.{0, 0}
      (⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ :
        {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}) 3 (3 / 20) := by
  refine not_hasEuclideanSplitting_ge_two_at_halfplane_boundary (εm := 0) (h := 1 / 50)
    le_rfl (by norm_num) (fun x => x.1) (fun x _ y _ => ?_) (fun x _ => x.2) (by norm_num)
    (by norm_num) (by simp) (by simp) (by norm_num)
  rw [Subtype.dist_eq, dist_eq_norm]
  simp

end DifferentialGeometry.MetricGeometry
