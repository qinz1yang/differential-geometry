module

public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Center
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardPrimes

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isPrime_of_center_nontrivial (P : ConnectedClosedOrientedManifold.{u} 3) (p : P.Carrier)
    (z : FundamentalGroup P.Carrier p) (hz : z ≠ 1) (hc : ∀ x, x * z = z * x) : IsPrime P :=
  isPrime_of_freelyIndecomposable P p (DifferentialGeometry.GroupTheory.freelyIndecomposable_of_center_nontrivial _ z hz hc)

end DifferentialGeometry.Topology.ThreeManifold
