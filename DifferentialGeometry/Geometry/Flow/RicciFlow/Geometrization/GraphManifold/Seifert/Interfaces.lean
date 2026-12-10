module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Interfaces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardCertificates
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.ConnectedSum

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

namespace BlockedPresentation

variable {W : CompactCarrier.{u}}

end BlockedPresentation

namespace TorusPresentation

variable {W : CompactCarrier.{u}}

end TorusPresentation

namespace ProductFibredPiece

variable {W : CompactCarrier.{u}} {G : Seifert.TorusPresentation.{u} W} {i : Fin G.components.count}
  {k : ℕ}

end ProductFibredPiece

namespace BlockedPresentation

variable {W : CompactCarrier.{u}}

end BlockedPresentation

theorem geometricDecomposition_of_isStandardFactor {Q : ConnectedClosedOrientedManifold.{u} 3}
    (hQ : isStandardFactor Q) : Nonempty (GeometricDecomposition Q) :=
  ⟨(standardFactorCertificate Q hQ).geometricFactors ⟨0, Nat.one_pos⟩⟩

theorem geometricDecomposition_of_seifertFactor (hT : Seifert.ClosedTriangleBlockGeometry.{u})
    (hU : Seifert.GoodBlockUnionGeometry.{u}) {Q : ConnectedClosedOrientedManifold.{u} 3}
    (hQ : Seifert.SeifertFactor Q) : Nonempty (GeometricDecomposition Q) := by
  rcases hQ with h | h | h
  · exact geometricDecomposition_of_isStandardFactor h
  · exact hT Q h
  · exact hU Q h

theorem geometricDecomposition_of_finiteConnectedSum_of_isPrime
    (hT : Seifert.ClosedTriangleBlockGeometry.{u}) (hU : Seifert.GoodBlockUnionGeometry.{u})
    {P : ConnectedClosedOrientedManifold.{u} 3} (hP : IsPrime P)
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) (hL : ∀ Q ∈ L, Seifert.SeifertFactor Q)
    (e : ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold P.toClosedOrientedManifold) :
    Nonempty (GeometricDecomposition P) :=
  DifferentialGeometry.Topology.ThreeManifold.geometricDecomposition_of_finiteConnectedSum_of_isPrime
    hP L (fun Q hQ => geometricDecomposition_of_seifertFactor hT hU (hL Q hQ)) e

theorem exists_geometric_decomposition_of_prime_rawGraphPresentation_of_inputs
    (hS : Seifert.SeifertRefinement.{u}) (hT : Seifert.ClosedTriangleBlockGeometry.{u})
    (hU : Seifert.GoodBlockUnionGeometry.{u}) (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : IsPrime P) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P)) :
    Nonempty (GeometricDecomposition P) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hS P G
  exact DifferentialGeometry.Topology.ThreeManifold.geometricDecomposition_of_finiteConnectedSum_of_isPrime
    hP L (fun Q hQ => geometricDecomposition_of_seifertFactor hT hU (hL Q hQ)) e

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
