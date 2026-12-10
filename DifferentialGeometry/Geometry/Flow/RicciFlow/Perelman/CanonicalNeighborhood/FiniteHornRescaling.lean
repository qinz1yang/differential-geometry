module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRadial
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornBarrier

public section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]

theorem AnnularConvergence.eventually_rescaled_relation_distance_le
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
    {ray : EndRay H.endpoint} {d : ℕ → ℝ} (C : AnnularConvergence H angles ray d)
    {a b B : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (hQ : ∀ i, 0 < metricScalarAt g (ray.point (d i)))
    (hupper : ∀ᶠ i in atTop, metricScalarAt g (ray.point (d i)) * d i ^ 2 ≤ B) :
    ∀ᶠ i in atTop, ∀ x w, (x, w) ∈ C.relation a b i →
      Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
        (ray.point (d i)) w ≤ (1 + b) * Real.sqrt B := by
  have hb : 0 ≤ 1 + b := by linarith
  filter_upwards [C.annuli a b ha hab, hupper] with i hi hBi
  intro x w hxw
  exact (rescaled_distance_to_ray_le_of_radial_le H ray (hQ i) (hd i) w
    ((hi.2.1 x w hxw).2.2)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBi) hb)

theorem AnnularConvergence.eventually_rescaled_relation_distortion
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
    {ray : EndRay H.endpoint} {d : ℕ → ℝ} (C : AnnularConvergence H angles ray d)
    {a b B : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (hupper : ∀ᶠ i in atTop, metricScalarAt g (ray.point (d i)) * d i ^ 2 ≤ B) :
    ∀ᶠ i in atTop, ∀ hQ : 0 < metricScalarAt g (ray.point (d i)),
      ∀ x w y z, (x, w) ∈ C.relation a b i → (y, z) ∈ C.relation a b i →
      |Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) * Metric.coneDistance x y -
        Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) hQ g) w z| <
          Real.sqrt B * C.error a b i := by
  filter_upwards [C.annuli a b ha hab, hupper] with i hi hBi
  intro hQ x w y z hxw hyz
  have hroot : 0 < Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) :=
    Real.sqrt_pos.mpr (mul_pos hQ (sq_pos_of_pos (hd i).1))
  rw [rescaled_distance_eq_radial_scale_mul H hQ (hd i).1, ← mul_sub,
    abs_mul, abs_of_pos hroot]
  exact (mul_lt_mul_of_pos_left (hi.2.2.2.2.1 x w y z hxw hyz) hroot).trans_le
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hBi) (C.error_pos a b i).le)

theorem AnnularConvergence.exists_rescaled_annular_capture_bounds
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
    {ray : EndRay H.endpoint} {d : ℕ → ℝ} (C : AnnularConvergence H angles ray d)
    {a b B : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length) (hzero : Tendsto d atTop (𝓝 0))
    (hupper : ∀ᶠ i in atTop, metricScalarAt g (ray.point (d i)) * d i ^ 2 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∃ hQ : 0 < metricScalarAt g (ray.point (d i)),
        (∀ x w, (x, w) ∈ C.relation a b i →
          Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) hQ g)
            (ray.point (d i)) w ≤ (1 + b) * Real.sqrt B) ∧
        (∀ η : ℝ, 0 < η → ∀ w : W,
          Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) hQ g)
            (ray.point (d i)) w < η * Real.sqrt c →
          dist (w : UniformSpace.Completion W) H.endpoint / d i ∈ Ioo (1 - η) (1 + η)) ∧
        (∀ x, x.1 ∈ Icc a b → ∃ y w, (y, w) ∈ C.relation a b i ∧
          Metric.coneDistance x y < C.error a b i ∧
          Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) hQ g)
            (ray.point (d i)) w ≤ (1 + b) * Real.sqrt B) := by
  obtain ⟨c, hc, hlower⟩ := twoScale_lower_bound H ray d hd hzero
  refine ⟨c, hc, ?_⟩
  filter_upwards [C.annuli a b ha hab, hlower, hupper] with i hi hci hBi
  have hQ : 0 < metricScalarAt g (ray.point (d i)) :=
    (mul_pos_iff_of_pos_right (sq_pos_of_pos (hd i).1)).mp (hc.trans_le hci)
  have hbound : ∀ x w, (x, w) ∈ C.relation a b i →
      Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) hQ g)
        (ray.point (d i)) w ≤ (1 + b) * Real.sqrt B := by
    intro x w hxw
    exact (rescaled_distance_to_ray_le_of_radial_le H ray hQ (hd i) w
      ((hi.2.1 x w hxw).2.2)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBi) (by linarith))
  refine ⟨hQ, hbound, ?_, ?_⟩
  · intro η hη w hw
    exact radial_ratio_mem_Ioo_of_rescaled_distance_lt H ray hQ (hd i) hη hci w hw
  · intro x hx
    obtain ⟨y, w, hyw, hnear⟩ := hi.2.2.1 x hx
    exact ⟨y, w, hyw, hnear, hbound y w hyw⟩

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

end
