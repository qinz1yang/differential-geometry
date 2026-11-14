module

public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.InverseGram
public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Basic
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

noncomputable section
open DifferentialGeometry.RicciFlow

set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
