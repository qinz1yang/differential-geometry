module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

theorem exists_images_of_vertices_with_sources {X : Type*} [MetricSpace X] {W Y : Type*}
    [MetricSpace W] [MetricSpace Y] {n : ℕ} {p : X} {q : Y} {β εm : ℝ} (hβ : β ≤ 3 / 20)
    (f : KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β)
    (π : X → W)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |dist x y - dist (π x) (π y)| ≤ εm)
    {ι : Type*} (v : ι → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖v i‖ ≤ 5) :
    ∃ z : ι → W, (∀ i, ∃ x ∈ Metric.ball p 6, z i = π x) ∧
      (∀ i j, |dist (z i) (z j) - ‖v i - v j‖| < 5 * β + εm) ∧
      (∀ i, dist (z i) (π p) < ‖v i‖ + 3 * β + εm) := by
  have hβ0 := f.error_pos
  have hinv : (3 / 20 : ℝ)⁻¹ ≤ β⁻¹ := inv_anti₀ hβ0 hβ
  norm_num at hinv
  have hdist : ∀ i j, dist (WithLp.toLp 2 (v i, q)) (WithLp.toLp 2 (v j, q)) = ‖v i - v j‖ := by
    intro i j
    exact ((WithLp.isometry_prodMk_right q).dist_eq (v i) (v j)).trans (dist_eq_norm _ _)
  have hzero : ∀ i, dist (WithLp.toLp 2 (v i, q))
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) = ‖v i‖ := by
    intro i
    exact ((WithLp.isometry_prodMk_right q).dist_eq (v i) 0).trans (dist_zero_right _)
  obtain ⟨x, hx, -, hpair, hrad⟩ := f.witness_error
    (fun i => (WithLp.toLp 2 (v i, q) : WithLp 2 (EuclideanSpace ℝ (Fin n) × Y))) (fun i => by
      rw [hzero]
      linarith [hv i])
  have hxb : ∀ i, x i ∈ Metric.ball p 6 := fun i => by
    have h := hrad i
    simp only [hzero] at h
    rw [Metric.mem_ball]
    linarith [hv i]
  refine ⟨fun i => π (x i), fun i => ⟨x i, hxb i, rfl⟩, fun i j => ?_, fun i => ?_⟩
  · have h1 := hpair i j
    simp only [hdist] at h1
    have h2 := hπ (x i) (hxb i) (x j) (hxb j)
    rw [abs_lt] at h1 ⊢
    rw [abs_le] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := hrad i
    simp only [hzero] at h1
    have h2 := hπ (x i) (hxb i) p (Metric.mem_ball_self (by norm_num))
    rw [abs_le] at h2
    linarith [h2.1, h2.2]

end DifferentialGeometry.MetricGeometry
