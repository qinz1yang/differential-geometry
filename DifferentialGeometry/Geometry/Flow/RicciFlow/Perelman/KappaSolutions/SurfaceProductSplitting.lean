module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalSurfaceProductModelTransport
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Basepoint

@[expose] public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false
noncomputable section
open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  {a b : M}

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
