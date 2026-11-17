module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.AllOrders
public import DifferentialGeometry.Analysis.Order.DiagonalSubsequence
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.Ancient
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
public import DifferentialGeometry.Topology.Order.Dense

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff _root_.Topology
open Filter
open DifferentialGeometry.Geometry.Curvature

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [WeaklyLocallyCompactSpace M]

end CheegerGromovCompactness
end DifferentialGeometry
