module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalCoverEuler
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.ClosedTerminalPrimeNonneg

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

theorem closedTerminal_prime (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
    (B : Seifert.SeifertBlock (Geometrization.carrier Q) d) (hclosed : d.ports = 0) : IsPrime Q :=
  closedTerminal_prime_of_nonneg (fun Q d B hclosed hcones _ => Seifert.closedTriangle_fibre_nontrivial Q d B hclosed hcones) Q d B hclosed

theorem zeroSeamBlocked_prime {Q : ConnectedClosedOrientedManifold.{u} 3}
    (B : Seifert.BlockedPresentation (Geometrization.carrier Q))
    (hzero : B.base.pairing.count = 0) : IsPrime Q :=
  zeroSeamBlocked_prime_of_nonneg (fun Q d B hclosed hcones _ => Seifert.closedTriangle_fibre_nontrivial Q d B hclosed hcones) B hzero

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalPresentation.isPrime {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : Seifert.TerminalPresentation Q) : IsPrime Q :=
  T.isPrime_of_nonneg (fun Q d B hclosed hcones _ => Seifert.closedTriangle_fibre_nontrivial Q d B hclosed hcones)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
