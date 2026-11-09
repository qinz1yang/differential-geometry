module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeGraph
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeInjective
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeTwo
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardPrimes

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology (componentCarrier)

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem isPrime_of_torusPresentation {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (NoCuts.carrier Q))
    (hports : ∀ i, (T.pieceBoundaryTori i).incompressible)
    (hvert : ∀ i (x : T.components.piece i),
      IndecomposableNoncyclic (FundamentalGroup (T.components.piece i) x)) :
    IsPrime Q :=
  isPrime_of_freelyIndecomposable Q (chosenPoint Q)
    (T.indecomposableNoncyclic_of_vertex T.externalCount_eq_zero hports hvert (chosenPoint Q)).1

namespace BlockedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

theorem isPrime_of_vertex (B : BlockedPresentation (NoCuts.carrier Q)) (hB : B.IsGood)
    (hvert : ∀ i (x : (componentCarrier B.base.cutCarrier B.base.components i).Carrier),
      IndecomposableNoncyclic
        (FundamentalGroup (componentCarrier B.base.cutCarrier B.base.components i).Carrier x)) :
    IsPrime Q :=
  isPrime_of_torusPresentation B.base (B.pieceBoundaryTori_incompressible_of_isGood hB) hvert

theorem isPrime_of_fillingCount_le_one (B : BlockedPresentation (NoCuts.carrier Q))
    (hB : B.IsGood) (hn : 0 < B.base.pairing.count) (hf : ∀ i, (B.data i).fillingCount ≤ 1) :
    IsPrime Q :=
  B.isPrime_of_vertex hB fun i x => (B.block i).indecomposableNoncyclic_of_commute (hB i)
    (B.ports_ne_zero_of_pairing_pos hn i)
    ((B.block i).exists_fibreClass_commute_of_fillingCount_le_one (hf i)) x

end BlockedPresentation

theorem terminalUnion_prime {Q : ConnectedClosedOrientedManifold.{u} 3}
    (B : BlockedPresentation (NoCuts.carrier Q)) (hB : B.IsGood)
    (hn : 0 < B.base.pairing.count) : IsPrime Q :=
  B.isPrime_of_vertex hB fun i x =>
    (B.block i).indecomposableNoncyclic (hB i) (B.ports_ne_zero_of_pairing_pos hn i) x

theorem isPrime_of_goodBlockUnion_of_pairing_pos {Q : ConnectedClosedOrientedManifold.{u} 3}
    (h : ∃ B : BlockedPresentation (NoCuts.carrier Q), B.IsGood ∧ 0 < B.base.pairing.count) :
    IsPrime Q := by
  obtain ⟨B, hB, hn⟩ := h
  exact terminalUnion_prime B hB hn

end DifferentialGeometry.Topology.ThreeManifold.Seifert
