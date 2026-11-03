module

public import DifferentialGeometry.Analysis.Analytic.CompactlySupportedLaplaceTransform
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseAdaptedChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldPolar
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem endFn_fibreConst_of_coord {α β : Type*} {f : α → β} {fn : α → ℝ} {N : Set α}
    {e : β → ℝ} (h : ∀ y ∈ N, fn y = e (f y)) {y y' : α} (hy : y ∈ N) (hy' : y' ∈ N)
    (hf : f y = f y') : fn y = fn y' := by
  rw [h y hy, h y' hy', hf]

namespace ClosedChainOrientedRowsSource

section At

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
