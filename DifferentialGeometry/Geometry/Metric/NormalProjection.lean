module

public import DifferentialGeometry.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData

public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]

theorem inner_le_sqrt_inner_sub_smul_self_of_inner_eq_zero_and_inner_self_eq_one
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (W T ν : TangentSpace 𝓘(ℝ, E) p) (a : ℝ)
    (hνT : g.inner p ν T = 0) (hνν : g.inner p ν ν = 1) :
    g.inner p W ν ≤
      Real.sqrt (g.inner p (W - a • T) (W - a • T)) := by
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := 𝓘(ℝ, E)) g p).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, E) p) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) p) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace 𝓘(ℝ, E) p) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) p) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace 𝓘(ℝ, E) p) _ _ _ D.toCore.toCore
  have hg : ∀ v w : TangentSpace 𝓘(ℝ, E) p, g.inner p v w = Inner.inner ℝ v w := by
    intro v w
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := 𝓘(ℝ, E)) g p) v w]
    change D.inner v w = Inner.inner ℝ v w
    exact (DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D v w).symm
  have hνnorm : ‖ν‖ = 1 := by
    have hsq : ‖ν‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← hg ν ν, hνν]
    nlinarith [norm_nonneg ν]
  have hsqrt : Real.sqrt (g.inner p (W - a • T) (W - a • T)) = ‖W - a • T‖ := by
    rw [hg (W - a • T) (W - a • T), real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg (W - a • T))]
  rw [hsqrt, hg W ν]
  exact DifferentialGeometry.Analysis.inner_le_norm_sub_smul_of_inner_eq_zero_and_norm_eq_one
    W T ν a (by rw [← hg ν T]; exact hνT) hνnorm

end DifferentialGeometry
