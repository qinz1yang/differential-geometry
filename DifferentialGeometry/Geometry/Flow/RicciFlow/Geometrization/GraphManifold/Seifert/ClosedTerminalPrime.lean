module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.CentrePrime
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalFibre
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometryDispatch
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrime

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

namespace BlockedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

end BlockedPresentation

theorem closedBlock_prime_of_fibreClass_ne_one (Q : ConnectedClosedOrientedManifold.{u} 3)
    (d : Seifert.Data.SeifertData) (B : Seifert.SeifertBlock (Geometrization.carrier Q) d) (hclosed : d.ports = 0)
    (hnon : ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1) :
    IsPrime Q := by
  obtain ⟨p, hp⟩ := hnon
  obtain ⟨q, hq⟩ := Seifert.exists_closedFibreClass_commute Q d B hclosed
  exact isPrime_of_center_nontrivial Q (B.productToCarrier p) (B.fibreClass p) hp
    (B.fibreClass_commute_transfer q p hq)

theorem closedTerminal_prime_of
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      Seifert.SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : Seifert.SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      Seifert.SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → IsPrime Q)
    (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
    (B : Seifert.SeifertBlock (Geometrization.carrier Q) d) (hclosed : d.ports = 0) : IsPrime Q := by
  rcases Seifert.cones_length_le_two_or_eq_three d with hc | hc
  · exact hsmall Q d B hclosed hc
  rcases lt_or_ge 0 d.orbChi with hchi | hchi
  · have := hfin Q d B hclosed hc hchi
    exact isPrime_of_finite_fundamentalGroup Q (chosenPoint Q)
  · exact closedBlock_prime_of_fibreClass_ne_one Q d B hclosed (hnon Q d B hclosed hc hchi)

theorem closedTerminal_prime_of_standard
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      Seifert.SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : Seifert.SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      Seifert.SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → isStandardFactor Q)
    (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
    (B : Seifert.SeifertBlock (Geometrization.carrier Q) d) (hclosed : d.ports = 0) : IsPrime Q :=
  closedTerminal_prime_of hfin hnon
    (fun Q d B hp hc => isPrime_of_isStandardFactor Q (hsmall Q d B hp hc)) Q d B hclosed

theorem zeroSeamBlocked_prime_of
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      Seifert.SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : Seifert.SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      Seifert.SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → IsPrime Q)
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (B : Seifert.BlockedPresentation (Geometrization.carrier Q))
    (hzero : B.base.pairing.count = 0) : IsPrime Q := by
  let i : Fin B.base.components.count := ⟨0, B.base.components.count_pos⟩
  have h := B.ports_eq_zero_of_pairing_count_eq_zero hzero i
  exact closedTerminal_prime_of hfin hnon hsmall Q (B.data i) (B.zeroPortBlock i h) h

theorem zeroSeamBlocked_prime_of_standard
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      Seifert.SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData)
      (B : Seifert.SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : Seifert.Data.SeifertData),
      Seifert.SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → isStandardFactor Q)
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (B : Seifert.BlockedPresentation (Geometrization.carrier Q))
    (hzero : B.base.pairing.count = 0) : IsPrime Q :=
  zeroSeamBlocked_prime_of hfin hnon
    (fun Q d B hp hc => isPrime_of_isStandardFactor Q (hsmall Q d B hp hc)) B hzero

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
