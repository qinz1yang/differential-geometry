module

public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Center
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardPrimes

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization

theorem isPrime_of_center_nontrivial (P : ConnectedClosedOrientedManifold.{u} 3) (p : P.Carrier)
    (z : FundamentalGroup P.Carrier p) (hz : z ≠ 1) (hc : ∀ x, x * z = z * x) : ThreeManifold.IsPrime P :=
  isPrime_of_freelyIndecomposable P p (DifferentialGeometry.Topology.Algebra.Group.FreeProduct.freelyIndecomposable_of_center_nontrivial _ z hz hc)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
