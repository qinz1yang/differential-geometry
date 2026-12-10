module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.ClosedTerminalPrimeThreeCone
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminal
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandConditional

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

universe u

theorem graphPrimeStructure_of_normalize_of_elementarizeClosed
    (hM2 : MoveSplitTerminalRaw.{u}) (hE : ElementarizeClosed.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1) :
    GraphManifold.GraphPrimeStructure.{u} := by
  intro M G
  obtain ⟨L, hL, e⟩ := normalize_of_moves_of_elementarizeClosed hM2 hE M G
  refine ⟨L, fun Q hQ => ?_, e⟩
  obtain ⟨T⟩ := hL Q hQ
  exact ⟨T.isPrime_of_three_cone hfin hnon, ⟨T.raw⟩⟩

theorem graphPrimeStructure_of_normalize
    (hM2 : MoveSplitTerminalRaw.{u}) (hE : ElementarizeOnSubCollar.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1) :
    GraphManifold.GraphPrimeStructure.{u} :=
  graphPrimeStructure_of_normalize_of_elementarizeClosed hM2
    (elementarizeClosed_of_elementarizeOnSubCollar hE) hfin hnon

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
