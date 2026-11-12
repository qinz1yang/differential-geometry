module

public import DifferentialGeometry.Geometry.Curvature.RicciSharpUniformPerturbation
public import DifferentialGeometry.Geometry.Curvature.ScalarTrace
public import DifferentialGeometry.Analysis.LinearAlgebra.TraceBound

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.CheegerGromovCompactness

theorem abs_trace_le_of_sqrt_inner_bound
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (g : SmoothRiemannianMetric I N) (x : N)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (c : ℝ)
    (hA : ∀ v, Real.sqrt (g.inner x (A v) (A v)) ≤ c * Real.sqrt (g.inner x v v)) :
    |LinearMap.trace ℝ (TangentSpace I x) A| ≤ (Module.finrank ℝ E : ℝ) * c := by
  exact SmoothRiemannianMetric.abs_trace_le_of_sqrt_metric_bound g x A c hA

theorem abs_metricScalar_sub_le_of_small_metric_derivatives
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [BoundarylessManifold I N]
    (G gRef : SmoothRiemannianMetric I N) (y : N) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1 / 11)
    (hdim : Module.finrank ℝ E = 3)
    (hclose : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k G gRef gRef y ≤ eps)
    (href : ∀ v : TangentSpace I y,
      Real.sqrt (gRef.inner y (ricciSharp gRef y v) (ricciSharp gRef y v)) ≤
        (1 / 2) * Real.sqrt (gRef.inner y v v)) :
    |metricScalarAt G y - metricScalarAt gRef y| ≤ 2400 * eps := by
  have hbound (v : TangentSpace I y) :
      Real.sqrt (gRef.inner y (ricciSharp G y v - ricciSharp gRef y v)
          (ricciSharp G y v - ricciSharp gRef y v)) ≤
        (800 * eps) * Real.sqrt (gRef.inner y v v) := by
    have h := ricciSharp_difference_bound_of_small_metric_derivatives G gRef y eps
      (by linarith only [heps0, heps1]) hclose v
    dsimp only at h
    rw [hdim] at h
    push_cast at h
    have hb := href v
    have hs0 : 0 ≤ Real.sqrt (gRef.inner y v v) := Real.sqrt_nonneg _
    have hden : 0 < 1 - eps := by linarith only [heps1]
    apply h.trans
    rw [div_le_iff₀ hden]
    have hb' := mul_le_mul_of_nonneg_left hb heps0.le
    have h2 : eps * (eps * Real.sqrt (gRef.inner y v v)) ≤
        (1 / 11) * (eps * Real.sqrt (gRef.inner y v v)) :=
      mul_le_mul_of_nonneg_right heps1.le (mul_nonneg heps0.le hs0)
    have h3 : 0 ≤ eps * Real.sqrt (gRef.inner y v v) := mul_nonneg heps0.le hs0
    linarith only [hb', h2, h3]
  have htrace := abs_trace_le_of_sqrt_inner_bound gRef y
    ((ricciSharp G y).toLinearMap - (ricciSharp gRef y).toLinearMap) (800 * eps)
    (fun v => by simpa only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe] using hbound v)
  rw [map_sub, ← metricScalar_eq_trace_ricciSharp, ← metricScalar_eq_trace_ricciSharp] at htrace
  rw [hdim] at htrace
  push_cast at htrace
  linarith only [htrace]

end DifferentialGeometry.Geometry.Curvature
