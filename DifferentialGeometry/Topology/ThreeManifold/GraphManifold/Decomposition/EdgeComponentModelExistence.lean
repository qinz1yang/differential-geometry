module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleProduct
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeIntervalProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

theorem EdgeBundle.exists_edgeComponentModels (P : EdgeBundle W) :
    Nonempty (EdgeComponentModels P) := by
  obtain ⟨m, l, e, a, c, ε, ha, har, hc, hcr, hε⟩ := P.finite_interval_circle_components
  choose H hHr hHp hHd hHm using
    fun i => P.edge_interval_product (a i) (ha i) (e (Sum.inl i)) (har i)
  exact ⟨EdgeComponentModels.ofCircleProducts P m l e a ha har c hc hcr ε hε H hHr hHp hHd
    hHm⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
