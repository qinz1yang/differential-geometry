module

public import DifferentialGeometry.Geometry.Collapse.SublevelCore.BufferedMapsAtScale
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem pullbackMetricOn_refl {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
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

theorem identity_buffered_maps_at_scale {N : Type*} [MetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (g : SmoothRiemannianMetric I N) (n : N) {R : ℝ} (hR : 0 < R) :
    ∃ hU : Nonempty (⟨Metric.ball n (11 * R), Metric.isOpen_ball⟩ : TopologicalSpace.Opens N),
      ((openSubtypePartialDiffeomorph I _ hU).trans
        (DifferentialGeometry.PartialDiffeomorph.refl (I := I) N)).source = univ ∧
      Metric.closedBall n (10 * R) ⊆ Metric.ball n (11 * R) := by
  obtain ⟨i₀, -, hU, hsrc, -, -, hball⟩ := exists_shifted_buffered_maps_at_scale (M := fun _ => N)
    g (fun _ => g) n (fun _ => DifferentialGeometry.PartialDiffeomorph.refl (I := I) N)
    (fun r _ => ⟨0, fun _ => subset_univ _, fun C _ => by
      intro ε hε
      refine ⟨0, fun k _ => ?_⟩
      simp only [pullbackMetricOn_refl]
      rw [metricDerivNormSupOn_self]
      exact hε⟩) hR
  exact ⟨hU, hsrc i₀, hball⟩

end DifferentialGeometry.Geometry.Collapse
