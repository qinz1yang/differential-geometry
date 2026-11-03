module

public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve

end ProductCurve

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
