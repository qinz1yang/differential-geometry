module

public import DifferentialGeometry.Geometry.Thurston.ZeroCutHyperbolic
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.ZeroCutDecomposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.HyperbolicPrime

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.TorusDecomposition

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)

end DifferentialGeometry.Topology.TorusDecomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston

universe u

open DifferentialGeometry.Topology

theorem isPrime_of_zeroCut_hyperbolic (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M) (h : D.boundary.count = 0) (i : Fin D.components.count)
    (g : D.carrier.InteriorGeometry (D.components.piece i))
    (hg : letI := Manifold.interiorChartedSpace D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
          letI := Manifold.interiorIsManifold D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
          g.model = .hyperbolic) :
    IsPrime M :=
  isPrime_of_hyperbolicStructure M (D.carrierGeometryOfCountEqZero h i g) hg

theorem exists_prime_geometric_decomposition_of_zeroCut_hyperbolic
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M) (h : D.boundary.count = 0) (i : Fin D.components.count)
    (g : D.carrier.InteriorGeometry (D.components.piece i))
    (hg : letI := Manifold.interiorChartedSpace D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
          letI := Manifold.interiorIsManifold D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
          g.model = .hyperbolic) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) :=
  exists_prime_geometric_decomposition_of_hyperbolic_torusDecomposition M
    (D.carrierGeometryOfCountEqZero h i g) hg D (D.incompressible_of_count_eq_zero h)
    (D.geometryOfCountEqZero h (D.carrierGeometryOfCountEqZero h i g))

theorem geometrizes_of_zeroCut_hyperbolic (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M) (h : D.boundary.count = 0) (i : Fin D.components.count)
    (g : D.carrier.InteriorGeometry (D.components.piece i))
    (hg : letI := Manifold.interiorChartedSpace D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
          letI := Manifold.interiorIsManifold D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
          g.model = .hyperbolic) :
    Geometrizes M := by
  obtain ⟨P, hP⟩ := exists_prime_geometric_decomposition_of_zeroCut_hyperbolic M D h i g hg
  exact ⟨{ primeData := P, geometricFactors := fun j => Classical.choice (hP j) }⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston
