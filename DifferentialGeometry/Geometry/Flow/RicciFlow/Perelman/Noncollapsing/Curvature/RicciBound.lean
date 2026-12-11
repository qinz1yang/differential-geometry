module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciPointwise
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem ricci_ge_of_rm
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {time : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D}
    (B : Noncollapsing.FlowMetricBall S time) (hB : B.IsRmControlled)
    {t : Real}
    (ht : t ∈ Set.Icc ((time : Real) - B.radius ^ 2) (time : Real))
    {x : M} (hx : x ∈ B.setAt t) (v : TangentSpace I x) :
    -((Module.finrank Real E : Real) ^ 2 *
        Real.sqrt (1 / B.radius ^ 4)) *
          (S.metric t).inner x v v ≤
      ricciTensor (I := I) (S.metric t) x v v := by
  have hnorm : Noncollapsing.FlowMetricBall.rmNormSq S t x ≤ 1 / B.radius ^ 4 := by
    apply (le_div_iff₀ (pow_pos B.radius_pos 4)).2
    simpa only [mul_comm] using hB.2 t ht x hx
  have hroot :
      Real.sqrt
          (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4
            (metricRm04At (I := I) (M := M) (S.metric t) x)) ≤
        Real.sqrt (1 / B.radius ^ 4) := by
    apply Real.sqrt_le_sqrt
    simpa only [Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using hnorm
  exact DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricciLowerAt_of_rm
    (I := I) (S.metric t) hroot v

omit [SigmaCompactSpace M] in
theorem ricci_abs_of_rm
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {time : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D}
    (B : Noncollapsing.FlowMetricBall S time) (hB : B.IsRmControlled)
    {t : Real}
    (ht : t ∈ Set.Icc ((time : Real) - B.radius ^ 2) (time : Real))
    {x : M} (hx : x ∈ B.setAt t) (v : TangentSpace I x) :
    |ricciTensor (I := I) (S.metric t) x v v| ≤
      (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (1 / B.radius ^ 4) *
        (S.metric t).inner x v v := by
  have hnorm : Noncollapsing.FlowMetricBall.rmNormSq S t x ≤ 1 / B.radius ^ 4 := by
    apply (le_div_iff₀ (pow_pos B.radius_pos 4)).2
    simpa only [mul_comm] using hB.2 t ht x hx
  simpa only [Noncollapsing.FlowMetricBall.rmNormSq] using
    (DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound (I := I) S x v hnorm)

end

end DifferentialGeometry.RicciFlow.Perelman
