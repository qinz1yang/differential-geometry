module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.Metric.Rank.VertexConfigurations

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

section Images

variable {X : Type*} [MetricSpace X]

theorem exists_images_of_vertices {W Y : Type*} [MetricSpace W] [MetricSpace Y] {n : ℕ}
    {p : X} {q : Y} {β εm : ℝ} (hβ : β ≤ 3 / 20)
    (f : KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β)
    (π : X → W)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |dist x y - dist (π x) (π y)| ≤ εm)
    {ι : Type*} (v : ι → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖v i‖ ≤ 5) :
    ∃ z : ι → W, (∀ i j, |dist (z i) (z j) - ‖v i - v j‖| < 5 * β + εm) ∧
      (∀ i, dist (z i) (π p) < ‖v i‖ + 3 * β + εm) := by
  obtain ⟨z, -, hz, hzp⟩ := exists_images_of_vertices_with_sources hβ f π hπ v hv
  exact ⟨z, hz, hzp⟩

end Images

end DifferentialGeometry.MetricGeometry
