module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.ZeroCutHyperbolic

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.TorusDecomposition

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)

end DifferentialGeometry.Topology.TorusDecomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization

universe u

theorem exists_prime_geometric_decomposition_of_zeroCut_of_hyperbolic
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (h : D.boundary.count = 0) (i : Fin D.components.count)
    (hyperbolic : ∃ g : D.carrier.InteriorGeometry (D.components.piece i),
      letI := Manifold.interiorChartedSpace D.carrier.model ∞
        (M := D.carrier.pieceInterior (D.components.piece i))
      letI := Manifold.interiorIsManifold D.carrier.model ∞
        (M := D.carrier.pieceInterior (D.components.piece i))
      g.model = .hyperbolic) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  obtain ⟨g, hg⟩ := hyperbolic
  exact Thurston.exists_prime_geometric_decomposition_of_zeroCut_hyperbolic M D h i g hg

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
