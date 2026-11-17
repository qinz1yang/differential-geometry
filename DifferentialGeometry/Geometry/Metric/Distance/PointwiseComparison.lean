module

public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem edistOf_le_of_pointwise_le {g h : SmoothRiemannianMetric I M}
    (hle : ∀ x v, h.inner x v v ≤ g.inner x v v) (x y : M) :
    riemannianEDistOf h x y ≤ riemannianEDistOf g x y := by
  simpa using DifferentialGeometry.edistOf_le_of_quad g h one_pos
    (fun x v => by simpa using hle x v) x y

theorem edistOf_eq_of_pointwise_eq {g h : SmoothRiemannianMetric I M}
    (heq : ∀ x v, h.inner x v v = g.inner x v v) (x y : M) :
    riemannianEDistOf h x y = riemannianEDistOf g x y :=
  le_antisymm (edistOf_le_of_pointwise_le (fun x v => (heq x v).le) x y)
    (edistOf_le_of_pointwise_le (fun x v => (heq x v).ge) x y)

end DifferentialGeometry.Geometry.Metric
