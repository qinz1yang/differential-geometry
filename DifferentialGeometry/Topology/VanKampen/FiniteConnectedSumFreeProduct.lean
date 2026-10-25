import DifferentialGeometry.Topology.Manifold.LocallyPathConnected
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Finite
import DifferentialGeometry.Topology.VanKampen.ConnectedSumNeckRealization
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSum
import DifferentialGeometry.Topology.ConnectedSum.FiniteFundamentalGroup

set_option autoImplicit false

noncomputable section

universe u

namespace DifferentialGeometry.Topology

theorem fundamentalGroup_connectedSum_freeProduct
    (M N : ConnectedClosedOrientedManifold.{u} 3) :
    connectedSumBasedFreeProduct M N :=
  connectedSumBasedFreeProduct_of_finite_connected_sum M N

theorem fundamentalGroup_finiteConnectedSum_freeProduct :
    FiniteConnectedSumFreeProduct.{u} :=
  fun L x y => fundamental_group_finite_connected_sum_free_product (L := L) x y

end DifferentialGeometry.Topology
