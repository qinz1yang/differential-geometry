module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.RefinementEndgamePrime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.PrimeGeometricDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
universe u

theorem geometrizes_of_rawGraphPresentation
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) : Geometrizes M := by
  obtain ⟨D, hD⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.exists_prime_decomposition_of_rawGraphPresentation M G
  refine ⟨{ primeData := D, geometricFactors := fun i => ?_ }⟩
  exact Classical.choice
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.exists_geometric_decomposition_of_prime_rawGraphPresentation
      (D.factors.get i) (D.prime _ (List.get_mem _ _)) (Classical.choice (hD i)))

theorem exists_prime_geometric_decomposition_of_hyperbolicOrGraph
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : (i : Fin D.components.count) → GraphManifold.HyperbolicOrGraph D.carrier D.components i) :
    ∃ P : PrimeDecomposition M,
      ∀ i : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get i)) := by
  exact exists_prime_geometric_decomposition_of_pieceProfile M D incompressible
    fun i => match pieces i with
      | .hyperbolic g hg => .hyperbolic g hg
      | .graph G => .graph G

theorem geometrizes_of_hyperbolicOrGraph
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : (i : Fin D.components.count) → GraphManifold.HyperbolicOrGraph D.carrier D.components i) :
    Geometrizes M := by
  obtain ⟨P, hP⟩ :=
    exists_prime_geometric_decomposition_of_hyperbolicOrGraph M D incompressible pieces
  exact ⟨{ primeData := P, geometricFactors := fun i => Classical.choice (hP i) }⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
