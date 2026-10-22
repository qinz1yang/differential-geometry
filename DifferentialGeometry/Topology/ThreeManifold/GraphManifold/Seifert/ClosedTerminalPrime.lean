import DifferentialGeometry.Topology.ThreeManifold.Geometrization.CentrePrime
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalFibre
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometryDispatch

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace BlockedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

theorem ports_eq_zero_of_pairing_count_eq_zero (B : BlockedPresentation (NoCuts.carrier Q))
    (hzero : B.base.pairing.count = 0) (i : Fin B.base.components.count) :
    (B.data i).ports = 0 := by
  have : IsEmpty (B.base.OwnedSide i) := ⟨fun s => by
    rcases s with ⟨k | k | k, -⟩
    · exact Fin.elim0 (Fin.cast hzero k)
    · exact Fin.elim0 (Fin.cast hzero k)
    · exact Fin.elim0 (Fin.cast B.base.externalCount_eq_zero k)⟩
  rw [← (B.block i).externalCount_eq, B.externalCount_eq i, Fintype.card_eq_zero]

end BlockedPresentation

theorem closedBlock_prime_of_fibreClass_ne_one (Q : ConnectedClosedOrientedManifold.{u} 3)
    (d : SeifertData) (B : SeifertBlock (NoCuts.carrier Q) d) (hclosed : d.ports = 0)
    (hnon : ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1) :
    IsPrime Q := by
  obtain ⟨p, hp⟩ := hnon
  obtain ⟨q, hq⟩ := exists_closedFibreClass_commute Q d B hclosed
  exact isPrime_of_center_nontrivial Q (B.productToCarrier p) (B.fibreClass p) hp
    (B.fibreClass_commute_transfer q p hq)

theorem cones_length_le_two_or_eq_three (d : SeifertData) :
    d.cones.length ≤ 2 ∨ d.cones.length = 3 := by
  have h := d.ports_add_length_add_length
  have hk := d.k_le_three
  omega

theorem closedTerminal_prime_of
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → IsPrime Q)
    (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
    (B : SeifertBlock (NoCuts.carrier Q) d) (hclosed : d.ports = 0) : IsPrime Q := by
  rcases cones_length_le_two_or_eq_three d with hc | hc
  · exact hsmall Q d B hclosed hc
  rcases lt_or_ge 0 d.orbChi with hchi | hchi
  · have := hfin Q d B hclosed hc hchi
    exact isPrime_of_finite_fundamentalGroup Q (chosenPoint Q)
  · exact closedBlock_prime_of_fibreClass_ne_one Q d B hclosed (hnon Q d B hclosed hc hchi)

theorem closedTerminal_prime_of_standard
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → isStandardFactor Q)
    (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
    (B : SeifertBlock (NoCuts.carrier Q) d) (hclosed : d.ports = 0) : IsPrime Q :=
  closedTerminal_prime_of hfin hnon
    (fun Q d B hp hc => isPrime_of_isStandardFactor Q (hsmall Q d B hp hc)) Q d B hclosed

theorem zeroSeamBlocked_prime_of
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → IsPrime Q)
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (B : BlockedPresentation (NoCuts.carrier Q)) (_hB : B.IsGood)
    (hzero : B.base.pairing.count = 0) : IsPrime Q := by
  let i : Fin B.base.components.count := ⟨0, B.base.components.count_pos⟩
  have h := B.ports_eq_zero_of_pairing_count_eq_zero hzero i
  exact closedTerminal_prime_of hfin hnon hsmall Q (B.data i) (B.zeroPortBlock i h) h

theorem zeroSeamBlocked_prime_of_standard
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hsmall : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length ≤ 2 → isStandardFactor Q)
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (B : BlockedPresentation (NoCuts.carrier Q)) (hB : B.IsGood)
    (hzero : B.base.pairing.count = 0) : IsPrime Q :=
  zeroSeamBlocked_prime_of hfin hnon
    (fun Q d B hp hc => isPrime_of_isStandardFactor Q (hsmall Q d B hp hc)) B hB hzero

end DifferentialGeometry.Topology.ThreeManifold.Seifert
