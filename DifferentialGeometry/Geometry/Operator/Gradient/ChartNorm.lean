module

public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sq_chartPartialDeriv_le_chartBasisVecFiber_inner_mul_gradFun_inner
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hx : x ∈ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α f)
        (extChartAt I α x)) ^ 2 ≤
      g.inner x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) *
        g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
    exact hx
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source]
    exact hx
  have hxint : extChartAt I α x ∈ interior (extChartAt I α).target :=
    DifferentialGeometry.Geometry.Operator.extChartAt_target_subset_interior_of_boundaryless
      (I := I) α ((extChartAt I α).map_source hxsrc)
  have hgrad : gradFun (I := I) g f x = gradChartLocal (I := I) g α f x :=
    (gradChartLocal_eq_gradFun (I := I) g α hf hbase hxint).symm
  have hinner :
      g.inner x (gradFun (I := I) g f x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α f)
          (extChartAt I α x) := by
    rw [hgrad]
    exact inner_gradChartLocal_chartBasis (I := I) g α f hbase i
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
    (I := I) g x (gradFun (I := I) g f x)
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
  rw [hinner] at hcs
  simpa only [mul_comm] using hcs

theorem sum_sq_chartPartialDeriv_le_frameSum_mul_metricInner_gradFun
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hx : x ∈ (chartAt H α).source) :
    (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α f)
          (extChartAt I α x)) ^ 2) ≤
      (∑ i : Fin (Module.finrank ℝ E),
        g.inner x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)) *
        g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) := by
  classical
  calc
    (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α f)
          (extChartAt I α x)) ^ 2) ≤
        ∑ i : Fin (Module.finrank ℝ E),
          g.inner x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) *
            g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) :=
      Finset.sum_le_sum fun i _ =>
        sq_chartPartialDeriv_le_chartBasisVecFiber_inner_mul_gradFun_inner
          (I := I) g α hf hx i
    _ = _ := (Finset.sum_mul ..).symm

end Operator
end Geometry
end DifferentialGeometry
