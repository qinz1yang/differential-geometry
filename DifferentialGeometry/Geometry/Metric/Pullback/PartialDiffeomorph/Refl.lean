module

public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle Set
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem PartialDiffeomorph.pullbackMetricOn_refl {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens N) :
    PartialDiffeomorph.pullbackMetricOn (DifferentialGeometry.PartialDiffeomorph.refl (I := I) N)
      U (subset_univ _) g = g.restrictOpen U := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  refine (PartialDiffeomorph.pullbackMetricOn_inner
    (DifferentialGeometry.PartialDiffeomorph.refl (I := I) N) U (subset_univ _) g x v w).trans ?_
  change g.inner (x : N) (mfderiv I I (id : N → N) (x : N) v)
    (mfderiv I I (id : N → N) (x : N) w) = _
  rw [mfderiv_id]
  rfl

end DifferentialGeometry
