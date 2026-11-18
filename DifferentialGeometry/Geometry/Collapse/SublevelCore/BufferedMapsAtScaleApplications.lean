module

public import DifferentialGeometry.Geometry.Metric.Convergence.BufferedMapsAtScale
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Refl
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
      simp only [DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn_refl]
      rw [metricDerivNormSupOn_self]
      exact hε⟩) hR
  exact ⟨hU, hsrc i₀, hball⟩

end DifferentialGeometry.Geometry.Collapse
