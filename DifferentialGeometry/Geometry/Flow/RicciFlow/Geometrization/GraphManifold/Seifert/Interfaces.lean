import DifferentialGeometry.Topology.ThreeManifold.Geometrization.StandardCertificates
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Transport
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Interfaces
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardCertificates

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace BlockedPresentation

variable {W : CompactCarrier.{u}}

end BlockedPresentation

namespace TorusPresentation

variable {W : CompactCarrier.{u}}

end TorusPresentation

namespace ProductFibredPiece

variable {W : CompactCarrier.{u}} {G : TorusPresentation.{u} W} {i : Fin G.components.count}
  {k : ℕ}

end ProductFibredPiece

namespace BlockedPresentation

variable {W : CompactCarrier.{u}}

end BlockedPresentation

theorem geometricDecomposition_of_isStandardFactor {Q : ConnectedClosedOrientedManifold.{u} 3}
    (hQ : isStandardFactor Q) : Nonempty (GeometricDecomposition Q) :=
  ⟨(standardFactorCertificate Q hQ).geometricFactors ⟨0, Nat.one_pos⟩⟩

theorem geometricDecomposition_of_seifertFactor (hT : ClosedTriangleBlockGeometry.{u})
    (hU : GoodBlockUnionGeometry.{u}) {Q : ConnectedClosedOrientedManifold.{u} 3}
    (hQ : SeifertFactor Q) : Nonempty (GeometricDecomposition Q) := by
  rcases hQ with h | h | h
  · exact geometricDecomposition_of_isStandardFactor h
  · exact hT Q h
  · exact hU Q h

theorem geometricDecomposition_of_finiteConnectedSum_of_isPrime
    (hT : ClosedTriangleBlockGeometry.{u}) (hU : GoodBlockUnionGeometry.{u})
    {P : ConnectedClosedOrientedManifold.{u} 3} (hP : IsPrime P)
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) (hL : ∀ Q ∈ L, SeifertFactor Q)
    (e : ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold P.toClosedOrientedManifold) :
    Nonempty (GeometricDecomposition P) := by
  induction L with
  | nil =>
    exact (geometricDecomposition_of_isStandardFactor
      isStandardFactor_standardThreeSphereLift).map fun D => D.transport e
  | cons Q L ih =>
    rcases diffeomorph_sphere_or_orientedDiffeomorph_of_finiteConnectedSum_of_isPrime hP e
      ⟨0, Nat.succ_pos _⟩ with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · obtain ⟨s⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph Q f
      obtain ⟨a⟩ : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (finiteConnectedSum (Q :: L)).toClosedOrientedManifold
          (connectedSum Q (finiteConnectedSum L)).toClosedOrientedManifold) :=
        DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph [Q] L
      obtain ⟨c⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph s
        (ClosedOrientedManifold.OrientedDiffeomorph.refl
          (finiteConnectedSum L).toClosedOrientedManifold)
      obtain ⟨l⟩ := connectedSum_sphere_left (finiteConnectedSum L)
      exact ih (fun R hR => hL R (List.mem_cons_of_mem Q hR)) ((a.trans (c.trans l)).symm.trans e)
    · exact (geometricDecomposition_of_seifertFactor hT hU
        (hL Q List.mem_cons_self)).map fun D => D.transport f

theorem exists_geometric_decomposition_of_prime_rawGraphPresentation_of_inputs
    (hS : SeifertRefinement.{u}) (hT : ClosedTriangleBlockGeometry.{u})
    (hU : GoodBlockUnionGeometry.{u}) (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : IsPrime P) (G : RawGraphPresentation (NoCuts.carrier P)) :
    Nonempty (GeometricDecomposition P) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hS P G
  exact geometricDecomposition_of_finiteConnectedSum_of_isPrime hT hU hP L hL e

end DifferentialGeometry.Topology.ThreeManifold.Seifert
