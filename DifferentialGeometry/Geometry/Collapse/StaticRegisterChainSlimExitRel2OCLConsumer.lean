import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimExitRel2OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimExitAtOCL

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

namespace ClosedChainEZRowsSource

section At

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
