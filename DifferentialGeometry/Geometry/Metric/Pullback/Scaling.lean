module

public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Geometry.Metric.Scaling

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}

theorem localPullInner_scaleMetric
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F] [FiniteDimensional Real F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric J N) (f : M' → N) (x : M') :
    localPullInner (I := I) (J := J) (scaleMetric (I := J) c hc g) f x =
      c • localPullInner (I := I) (J := J) g f x := by
  ext a b
  simp only [localPullInner_apply, scaleMetric_inner, smul_apply, smul_eq_mul]

end DifferentialGeometry
