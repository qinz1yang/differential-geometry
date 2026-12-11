module

public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem scalar_le_of_rm
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {time : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D}
    (B : Noncollapsing.FlowMetricBall S time) (hB : B.IsRmControlled)
    {t : ℝ} (ht : t ∈ Set.Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ))
    {x : M} (hx : x ∈ B.setAt t) :
    DifferentialGeometry.Geometry.Curvature.metricScalarAt
        (I := I) (M := M) (S.metric t) x ≤
      (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
        Real.sqrt (1 / B.radius ^ 4) := by
  have hnorm : Noncollapsing.FlowMetricBall.rmNormSq S t x ≤ 1 / B.radius ^ 4 := by
    apply (le_div_iff₀ (pow_pos B.radius_pos 4)).2
    simpa only [mul_comm] using hB.2 t ht x hx
  have hscalar :=
    DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
      (I := I) (M := M) (S.metric t) x
  have hscalar' :
      |DifferentialGeometry.Geometry.Curvature.metricScalarAt
          (I := I) (M := M) (S.metric t) x| ≤
        (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
          Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq S t x) := by
    change |DifferentialGeometry.Geometry.Curvature.metricScalarAt
        (I := I) (M := M) (S.metric t) x| ≤
      (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) (S.metric t) x))
    exact hscalar
  calc
    DifferentialGeometry.Geometry.Curvature.metricScalarAt
        (I := I) (M := M) (S.metric t) x ≤
        |DifferentialGeometry.Geometry.Curvature.metricScalarAt
          (I := I) (M := M) (S.metric t) x| := le_abs_self _
    _ ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
        Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq S t x) := hscalar'
    _ ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
        Real.sqrt (1 / B.radius ^ 4) := by
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (sq_nonneg _)

omit [SigmaCompactSpace M] in
theorem scalar_ge_of_rm
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {time : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D}
    (B : Noncollapsing.FlowMetricBall S time) (hB : B.IsRmControlled)
    {t : ℝ} (ht : t ∈ Set.Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ))
    {x : M} (hx : x ∈ B.setAt t) :
    -((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
        Real.sqrt (1 / B.radius ^ 4)) ≤
      DifferentialGeometry.Geometry.Curvature.metricScalarAt
        (I := I) (M := M) (S.metric t) x := by
  have hnorm : Noncollapsing.FlowMetricBall.rmNormSq S t x ≤ 1 / B.radius ^ 4 := by
    apply (le_div_iff₀ (pow_pos B.radius_pos 4)).2
    simpa only [mul_comm] using hB.2 t ht x hx
  have hscalar :=
    DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
      (I := I) (M := M) (S.metric t) x
  have hscalar' :
      |DifferentialGeometry.Geometry.Curvature.metricScalarAt
          (I := I) (M := M) (S.metric t) x| ≤
        (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
          Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq S t x) := by
    simpa only [Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      DifferentialGeometry.Geometry.Curvature.metricRm04_apply] using hscalar
  have habs :
      |DifferentialGeometry.Geometry.Curvature.metricScalarAt
          (I := I) (M := M) (S.metric t) x| ≤
        (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
          Real.sqrt (1 / B.radius ^ 4) :=
    hscalar'.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (sq_nonneg _))
  calc
    -((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
        Real.sqrt (1 / B.radius ^ 4)) ≤
        -|DifferentialGeometry.Geometry.Curvature.metricScalarAt
          (I := I) (M := M) (S.metric t) x| := neg_le_neg habs
    _ ≤ DifferentialGeometry.Geometry.Curvature.metricScalarAt
        (I := I) (M := M) (S.metric t) x := neg_abs_le _

end

end DifferentialGeometry.RicciFlow.Perelman
