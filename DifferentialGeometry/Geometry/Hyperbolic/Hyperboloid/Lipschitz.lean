import Mathlib.Algebra.Order.Floor.Ring
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Geodesic
import DifferentialGeometry.Topology.MetricSpace.CoveringLipschitz
import DifferentialGeometry.Topology.MetricSpace.LocalLipschitzComposition
import DifferentialGeometry.Topology.MetricSpace.GeodesicLipschitz

open scoped Topology NNReal

namespace DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_geodesic_segment (x y : Hyperboloid E) :
    ∃ c : ℝ → Hyperboloid E, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
      ∀ s t : ℝ, s ≤ t → dist (c s) (c t) ≤ dist x y * (t - s) := by
  by_cases hxy : x = y
  · subst y
    refine ⟨fun _ => x, continuous_const, rfl, rfl, ?_⟩
    intro s t hst
    simp
  · obtain ⟨c, hc, hc0, hc1⟩ := exists_isometry_through hxy
    refine ⟨fun t => c (dist x y * t),
      hc.continuous.comp (continuous_const.mul continuous_id), ?_, ?_, ?_⟩
    · simpa using hc0
    · simpa only [mul_one] using hc1
    · intro s t hst
      have hd : 0 ≤ dist x y := dist_nonneg
      have heq : dist (c (dist x y * s)) (c (dist x y * t)) = dist x y * (t - s) := by
        rw [hc.dist_eq, Real.dist_eq]
        rw [show dist x y * s - dist x y * t = -(dist x y * (t - s)) by ring]
        rw [abs_neg, abs_of_nonneg (mul_nonneg hd (sub_nonneg.mpr hst))]
      exact heq.le

theorem lipschitzWith_of_locally_lipschitzOnWith
    {Y : Type*} [PseudoEMetricSpace Y] {f : Hyperboloid E → Y} {L : ℝ≥0}
    (hf : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith L f U) :
    LipschitzWith L f :=
  Metric.lipschitzWith_of_locally_lipschitzOnWith exists_geodesic_segment hf

theorem lipschitzWith_of_lift
    {Y B : Type*} [PseudoEMetricSpace Y] [PseudoEMetricSpace B]
    {f : Hyperboloid E → Y} {p : Y → B} {L : ℝ≥0}
    (hf : Continuous f)
    (hp : ∀ y, ∃ V ∈ 𝓝 y, ∀ u ∈ V, ∀ v ∈ V, edist u v ≤ edist (p u) (p v))
    (hcomp : LipschitzWith L (p ∘ f)) : LipschitzWith L f :=
  lipschitzWith_of_locally_lipschitzOnWith
    (Metric.exists_lipschitzOnWith_nhds_of_comp hf hp hcomp)

theorem lipschitzWith_lift_of_image_ball
    {A B Y : Type*} [PseudoEMetricSpace A] [PseudoEMetricSpace B] [PseudoMetricSpace Y]
    {f : A → B} {q : Hyperboloid E → A} {p : Y → B} {F : Hyperboloid E → Y}
    {L : ℝ≥0} (hF : Continuous F) (hp : IsLocallyInjective p)
    (hball : ∀ y r, 0 < r → p '' Metric.ball y r = Metric.eball (p y) (ENNReal.ofReal r))
    (hcomm : ∀ x, p (F x) = f (q x)) (hq : LipschitzWith 1 q)
    (hf : LipschitzWith L f) : LipschitzWith L F := by
  apply lipschitzWith_of_lift hF (Metric.exists_nhds_edist_le_of_image_ball hp hball)
  have heq : p ∘ F = f ∘ q := funext hcomm
  rw [heq]
  simpa only [mul_one] using hf.comp hq

theorem dist_le_mul_add_of_dist_le_one
    {Y : Type*} [PseudoMetricSpace Y] {f : Hyperboloid E → Y} {B : ℝ}
    (hf : ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ B)
    (x y : Hyperboloid E) : dist (f x) (f y) ≤ B * dist x y + B :=
  Metric.dist_le_mul_add_of_dist_le_one_of_segments exists_geodesic_segment hf x y

end DifferentialGeometry.Hyperboloid
