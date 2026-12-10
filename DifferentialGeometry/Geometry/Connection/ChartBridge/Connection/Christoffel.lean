module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel.Defs
public import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula

public section

noncomputable section

open Set
open scoped BigOperators ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Connection.ChartBridge


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartChristoffel_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    Christoffel.chartChristoffel (I := I) g α i j k y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        Operator.chartInvGramMatrix (I := I) g α ((extChartAt I α).symm y) k l *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) y +
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    Christoffel.chartChristoffel (I := I) g α i j k y =
      Christoffel.chartChristoffel (I := I) g α j i k y := by
  classical
  rw [chartChristoffel_def, chartChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  congr 1
  have hsym : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α j i :=
    funext (fun y' => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_symm (I := I) g α i j y')
  rw [show DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α j i) y from by
    rw [hsym]]
  ring

end DifferentialGeometry.Geometry.Connection.ChartBridge

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
lemma chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y *
          chartChristoffelBracket (I := I) g α i j l y := by
  rw [ChartBridge.chartChristoffel_def]
  rfl

end DifferentialGeometry.Geometry.Connection
