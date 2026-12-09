module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteFundamentalGroup

public section

set_option autoImplicit false

noncomputable section

universe u

namespace DifferentialGeometry.Topology

theorem fundamentalGroup_finiteConnectedSum_freeProduct :
    FiniteConnectedSumFreeProduct.{u} :=
  fun L x y => fundamental_group_finite_connected_sum_free_product (L := L) x y

end DifferentialGeometry.Topology
