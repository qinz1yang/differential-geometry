module

public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

theorem le_add_of_quad_le_of_edist_le
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g g' : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (hu : ∀ x v, g.inner x v v ≤ c * g'.inner x v v)
    {f : M → ℝ} (hf : ∀ y z, f y ≤ f z + (riemannianEDistOf g y z).toReal)
    {z y : M} {a : ℝ} (ha : 0 ≤ a)
    (hzy : riemannianEDistOf g' z y ≤ ENNReal.ofReal a) :
    f y ≤ f z + Real.sqrt c * a := by
  have hcap := edistOf_le_of_quad (I := I) g' g hc hu z y
  have hmono : riemannianEDistOf (I := I) g z y ≤
      ENNReal.ofReal (Real.sqrt c * a) := by
    refine hcap.trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
    exact mul_le_mul' le_rfl hzy
  have hreal : (riemannianEDistOf (I := I) g z y).toReal ≤ Real.sqrt c * a := by
    rw [← ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg c) ha)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono
  have h := hf y z
  rw [riemannianEDistOf_comm] at h
  linarith

end DifferentialGeometry.Geometry.Metric
