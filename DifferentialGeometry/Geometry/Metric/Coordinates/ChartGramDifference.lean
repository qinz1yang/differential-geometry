module

public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartGramOnE_sub_eq_chartGramOnE_metricDifference
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (a b : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (fun y : E => DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) g₁ α a b y -
        DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) g₂ α a b y)
      (fun y : E =>
        (metricTensorField (I := I) g₁ ((extChartAt I α).symm y) -
          metricTensorField (I := I) g₂ ((extChartAt I α).symm y))
          (fun k : Fin 2 => chartBasisVecFiber (I := I) α
            ((![a, b] : Fin 2 → Fin (Module.finrank ℝ E)) k)
            ((extChartAt I α).symm y)))
      (Set.univ : Set E) := by
  intro y _
  simp only [DifferentialGeometry.Geometry.Operator.chartGramOnE_def,
    chartGramMatrix_apply, metricTensorField_apply, Tensor0SSpace.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

end DifferentialGeometry.Geometry.Metric
