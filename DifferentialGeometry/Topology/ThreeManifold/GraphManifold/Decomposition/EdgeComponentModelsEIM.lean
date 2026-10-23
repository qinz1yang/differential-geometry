import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseComponentsEIM
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleProductECM
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeIntervalProductEIM

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}}

theorem EdgeBundle.exists_edgeComponentModels_EIM (P : EdgeBundle W) :
    Nonempty (EdgeComponentModels P) := by
  obtain ⟨m, l, e, a, c, ε, ha, har, hc, hcr, hε⟩ := P.finite_interval_circle_components_EIM
  choose H hHr hHp hHd hHm using
    fun i => P.edge_interval_product_EIM (a i) (ha i) (e (Sum.inl i)) (har i)
  exact ⟨EdgeComponentModels.ofCircleProducts_ECM P m l e a ha har c hc hcr ε hε H hHr hHp hHd
    hHm⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
