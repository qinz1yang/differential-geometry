module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M]

theorem metricDerivNormSupOn_mono {K : Set M} (hK : IsCompact K) {j k : ℕ} (hjk : j ≤ k)
    (gk gInf gRef : SmoothRiemannianMetric I M) :
    metricDerivNormSupOn (I := I) K j gk gInf gRef ≤
      metricDerivNormSupOn (I := I) K k gk gInf gRef := by
  refine Convergence.Time.metricDerivNormSupOn_le_of_forall (I := I) K j gk gInf gRef
    (metricDerivNormSupOn (I := I) K k gk gInf gRef)
    (metricDerivNormSupOn_nonneg K k gk gInf gRef) ?_
  intro a ha x hx
  exact derivNorm_le_sup (I := I) hK (ha.trans hjk) gk gInf gRef hx


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
