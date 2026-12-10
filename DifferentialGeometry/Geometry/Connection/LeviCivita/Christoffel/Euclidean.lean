module

public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic

public section

open scoped Manifold

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Geodesic.Equation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem chartGramOnE_euclideanMetric (x : V) (i j : Fin (Module.finrank ℝ V)) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (euclideanMetric (E := V)) x i j =
      fun _ => inner ℝ ((chartModelBasis V) i) ((chartModelBasis V) j) := by
  funext y
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, euclideanMetric_inner]
  simp only [Coordinates.Frame.chartBasisVecFiber, TangentBundle.symmL_model_space]
  rfl

theorem chartChristoffel_euclideanMetric (x : V) (i j k : Fin (Module.finrank ℝ V)) :
    ChartBridge.Christoffel.chartChristoffel (euclideanMetric (E := V)) x i j k = 0 := by
  funext y
  rw [ChartBridge.chartChristoffel_def]
  simp_rw [chartGramOnE_euclideanMetric]
  simp [partialDeriv]

theorem chartChristoffelContraction_euclideanMetric (x u v y : V) :
    chartChristoffelContraction (euclideanMetric (E := V)) x u v y = 0 := by
  rw [chartChristoffelContraction_def]
  simp_rw [DifferentialGeometry.Geometry.Connection.chartChristoffel_euclideanMetric]
  simp

end DifferentialGeometry.Geometry.Connection
