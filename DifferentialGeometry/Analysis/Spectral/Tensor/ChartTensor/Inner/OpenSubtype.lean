module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

public section

noncomputable section
open scoped Manifold
namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]

theorem chartGramBilin_opens_model
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (α b : U) (u w : E) :
    DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin (I := 𝓘(ℝ, E)) g α b u w = g.inner b u w := by
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramBilin_eq_innerJinv]
  simp only [DifferentialGeometry.Geometry.Metric.PointwiseInner.modelInnerAt_apply]
  unfold DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm
  rw [symmL_opens_model]
  rfl

end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner
