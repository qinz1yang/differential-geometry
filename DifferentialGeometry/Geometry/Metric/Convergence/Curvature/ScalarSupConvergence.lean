module

public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence

public section

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Geometry.Metric.Convergence.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem tendsto_metricScalarAt_of_metricDerivNormSupOn
    {g : ℕ → SmoothRiemannianMetric I M} {g₀ R : SmoothRiemannianMetric I M}
    (hconv : ∀ K : Set M, IsCompact K → ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      metricDerivNormSupOn K 2 (g n) g₀ R < e)
    {x : ℕ → M} {x₀ : M} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => Curvature.metricScalarAt (g n) (x n)) atTop (𝓝 (Curvature.metricScalarAt g₀ x₀)) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x₀
  have hcp : MetricCPConvergenceOn K 2 g g₀ R := fun e he =>
    eventually_atTop.mp (hconv K hK e he)
  exact (hcp.tendstoUniformlyOn_metricScalarAt hK).tendsto_comp
    (Curvature.metricScalar_smooth g₀).continuous.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hx, hx.eventually_mem hKx⟩)

end DifferentialGeometry.Geometry.Metric.Convergence.Curvature

end
