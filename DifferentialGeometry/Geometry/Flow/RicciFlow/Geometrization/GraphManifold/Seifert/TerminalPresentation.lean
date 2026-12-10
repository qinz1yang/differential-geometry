module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.TerminalUnionPrime
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalPresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.ClosedTerminalPrime

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem SeifertFactor.isPrime_of
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → IsPrime Q)
    {Q : ConnectedClosedOrientedManifold.{u} 3} (h : SeifertFactor Q) : IsPrime Q := by
  rcases h with hs | ⟨d, hp, -, ⟨B⟩⟩ | ⟨B, hB⟩
  · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.isPrime_of_isStandardFactor Q hs
  · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.closedTerminal_prime_of hfin hnon hsmall Q d B hp
  · rcases Nat.eq_zero_or_pos B.base.pairing.count with hz | hn
    · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.zeroSeamBlocked_prime_of hfin hnon hsmall B hz
    · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.terminalUnion_prime B hB hn

namespace TerminalPresentation

theorem isPrime_of
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → IsPrime Q)
    {Q : ConnectedClosedOrientedManifold.{u} 3} (T : TerminalPresentation Q) : IsPrime Q :=
  T.factor.isPrime_of hfin hnon hsmall

theorem isPrime_of_standard
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → isStandardFactor Q)
    {Q : ConnectedClosedOrientedManifold.{u} 3} (T : TerminalPresentation Q) : IsPrime Q :=
  T.isPrime_of hfin hnon fun Q d B hp hc => DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.isPrime_of_isStandardFactor Q (hsmall Q d B hp hc)

end TerminalPresentation

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
