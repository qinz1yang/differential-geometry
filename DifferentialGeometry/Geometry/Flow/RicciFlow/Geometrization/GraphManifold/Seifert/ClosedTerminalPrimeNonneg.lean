module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalFinite
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.ClosedTerminalPrimeThreeCone

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

theorem closedTerminal_prime_of_nonneg
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : Seifert.SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
    (B : Seifert.SeifertBlock (Geometrization.carrier Q) d) (hclosed : d.ports = 0) : IsPrime Q :=
  closedTerminal_prime_of_three_cone Seifert.closedTriangle_finite_fundamentalGroup hnon Q d B hclosed

theorem zeroSeamBlocked_prime_of_nonneg
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : Seifert.SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (B : Seifert.BlockedPresentation (Geometrization.carrier Q))
    (hzero : B.base.pairing.count = 0) : IsPrime Q :=
  zeroSeamBlocked_prime_of_three_cone Seifert.closedTriangle_finite_fundamentalGroup hnon B hzero

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalPresentation.isPrime_of_nonneg
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : Seifert.SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    {Q : ConnectedClosedOrientedManifold.{u} 3} (T : Seifert.TerminalPresentation Q) : IsPrime Q :=
  T.isPrime_of_three_cone Seifert.closedTriangle_finite_fundamentalGroup hnon

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
