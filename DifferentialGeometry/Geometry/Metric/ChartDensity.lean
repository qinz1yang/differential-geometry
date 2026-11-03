module

public import DifferentialGeometry.Geometry.Measure.Chart.GramOperator

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuousOn_chartDensity_of_continuousOn_chartGram
    {D' : RealTimeInterval} (G : MetricConnectionFamilyOn (I := I) (M := M) D')
    (x : M) {S : Set (ℝ × E)} (hG : ContinuousOn (chartGramOp G x) S) :
    ContinuousOn (fun z : ℝ × E =>
      chartDensity (G.metric z.1) x ((extChartAt I x).symm z.2)) S := by
  classical
  let e := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  let density : (E →L[ℝ] E) → ℝ := fun A =>
    Real.sqrt (Matrix.of fun i j : Fin (Module.finrank ℝ E) =>
      inner ℝ (A (e i)) (e j)).det
  have hmatrix : Continuous (fun A : E →L[ℝ] E =>
      Matrix.of fun i j : Fin (Module.finrank ℝ E) => inner ℝ (A (e i)) (e j)) :=
    continuous_matrix fun i j =>
      (continuous_id.clm_apply continuous_const).inner continuous_const
  have hd : Continuous density := Real.continuous_sqrt.comp hmatrix.matrix_det
  have hc := hd.comp_continuousOn hG
  simpa only [density, Function.comp_def, e, chartDensity_eq_sqrt_det_chartGramOp] using hc

end DifferentialGeometry.Geometry.Metric
