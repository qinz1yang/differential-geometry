module

public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Geodesic.Completion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck.FiniteHorn

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.raySubendScale_set_bddAbove (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) (i : ℕ) :
    BddAbove {R : ℝ | R ≤ ray.length ∧
      ∀ x : W, dist (x : UniformSpace.Completion W) H.endpoint < R → x ∈ H.subend i} :=
  ⟨ray.length, fun _ hR => hR.1⟩
private theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.exists_pos_mem_raySubendScale (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W)
    (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (i : ℕ) :
    ∃ R ∈ {R : ℝ | R ≤ ray.length ∧
      ∀ x : W, dist (x : UniformSpace.Completion W) H.endpoint < R →
        x ∈ H.subend i}, 0 < R := by
  obtain ⟨delta, hdelta, hball⟩ := Geometry.Neck.FiniteHorn.finiteHorn_ball_subset_subend g H i
  refine ⟨min delta ray.length / 2, ⟨?_, ?_⟩, half_pos (lt_min hdelta ray.length_pos)⟩
  · have := min_le_right delta ray.length
    linarith [ray.length_pos]
  · intro x hx
    exact hball x (lt_of_lt_of_le hx (by
      have := min_le_left delta ray.length
      linarith))
theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.raySubendScale_set_nonempty (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) (i : ℕ) :
    {R : ℝ | R ≤ ray.length ∧
      ∀ x : W, dist (x : UniformSpace.Completion W) H.endpoint < R →
        x ∈ H.subend i}.Nonempty :=
  (exists_pos_mem_raySubendScale g H ray i).imp (fun _ hR => hR.1)

end DifferentialGeometry.Geometry.Neck.FiniteHorn
