import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeStructure
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereInstances
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.SphereInstances
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Prime
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereSummand
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Statement
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Blocks
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Data
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Normalize
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminal
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeVertex
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandOccurrence
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

theorem exists_prime_decomposition_of_rawGraphPresentation_of_normalize
    (hM2 : MoveSplitTerminalRaw.{u}) (hE : ElementarizeOnSubCollar.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : RawGraphPresentation (NoCuts.carrier M)) :
    ∃ D : PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (RawGraphPresentation (NoCuts.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_rawGraphPresentation_of_graphPrimeStructure
    (graphPrimeStructure_of_normalize hM2 hE hfin hnon) M G

theorem geometrizes_of_rawGraphPresentation_of_normalize
    (hM2 : MoveSplitTerminalRaw.{u}) (hE : ElementarizeOnSubCollar.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hgeo : ∀ P : ConnectedClosedOrientedManifold.{u} 3, IsPrime P →
      RawGraphPresentation (NoCuts.carrier P) → Nonempty (GeometricDecomposition P))
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : RawGraphPresentation (NoCuts.carrier M)) :
    Geometrizes M :=
  geometrizes_of_rawGraphPresentation_of_graphPrimeStructure
    (graphPrimeStructure_of_normalize hM2 hE hfin hnon) hgeo M G

theorem sphereSummand_of_normalize_of_occurrence
    (hM2 : MoveSplitTerminalRaw.{u}) (hE : ElementarizeOnSubCollar.{u})
    (hfin : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData),
      SeifertBlock (NoCuts.carrier Q) d → d.ports = 0 → d.cones.length = 3 → 0 < d.orbChi →
        Finite (FundamentalGroup Q.Carrier (chosenPoint Q)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hO : NonsphereFactorOccurrence.{u}) {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (NoCuts.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P)
    (hP : IsPrime P) : Nonempty (RawGraphPresentation (NoCuts.carrier P)) :=
  rawGraphPresentation_sphereSummand_of_graphPrimeStructure_of_occurrence
    (graphPrimeStructure_of_normalize hM2 hE hfin hnon) hO G S hP

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
