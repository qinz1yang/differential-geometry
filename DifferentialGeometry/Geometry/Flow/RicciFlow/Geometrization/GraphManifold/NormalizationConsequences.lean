module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.PrimeStructure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.SphereInstances

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

universe u

theorem exists_prime_decomposition_of_rawGraphPresentation_of_normalize
    (hM2 : MoveSplitTerminalRaw.{u}) (hE : ElementarizeOnSubCollar.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    ∃ D : PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_rawGraphPresentation_of_graphPrimeStructure
    (graphPrimeStructure_of_normalize hM2 hE hfin hnon) M G

theorem geometrizes_of_rawGraphPresentation_of_normalize
    (hM2 : MoveSplitTerminalRaw.{u}) (hE : ElementarizeOnSubCollar.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hgeo : ∀ P : ConnectedClosedOrientedManifold.{u} 3, IsPrime P →
      Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P) → Nonempty (GeometricDecomposition P))
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    Geometrizes M :=
  geometrizes_of_rawGraphPresentation_of_graphPrimeStructure
    (graphPrimeStructure_of_normalize hM2 hE hfin hnon) hgeo M G

theorem sphereSummand_of_normalize_of_occurrence
    (hM2 : MoveSplitTerminalRaw.{u}) (hE : ElementarizeOnSubCollar.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData),
      SeifertBlock (Geometrization.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : GraphManifold.Seifert.Data.SeifertData)
      (B : SeifertBlock (Geometrization.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hO : GraphManifold.NonsphereFactorOccurrence.{u}) {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P)
    (hP : IsPrime P) : Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P)) :=
  rawGraphPresentation_sphereSummand_of_graphPrimeStructure_of_occurrence
    (graphPrimeStructure_of_normalize hM2 hE hfin hnon) hO G S hP

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
