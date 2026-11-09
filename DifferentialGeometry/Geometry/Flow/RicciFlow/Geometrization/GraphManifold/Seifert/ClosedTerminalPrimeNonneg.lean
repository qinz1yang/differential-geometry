module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalFinite
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.ClosedTerminalPrimeThreeCone

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem closedTerminal_prime_of_nonneg
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
    (B : SeifertBlock (NoCuts.carrier Q) d) (hclosed : d.ports = 0) : IsPrime Q :=
  closedTerminal_prime_of_three_cone closedTriangle_finite_fundamentalGroup hnon Q d B hclosed

theorem zeroSeamBlocked_prime_of_nonneg
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (B : BlockedPresentation (NoCuts.carrier Q)) (hB : B.IsGood)
    (hzero : B.base.pairing.count = 0) : IsPrime Q :=
  zeroSeamBlocked_prime_of_three_cone closedTriangle_finite_fundamentalGroup hnon B hB hzero

theorem TerminalPresentation.isPrime_of_nonneg
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    {Q : ConnectedClosedOrientedManifold.{u} 3} (T : TerminalPresentation Q) : IsPrime Q :=
  T.isPrime_of_three_cone closedTriangle_finite_fundamentalGroup hnon

end DifferentialGeometry.Topology.ThreeManifold.Seifert
