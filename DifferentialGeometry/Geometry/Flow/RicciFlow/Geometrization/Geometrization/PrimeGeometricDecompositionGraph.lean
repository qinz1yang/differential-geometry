import DifferentialGeometry.Geometry.Thurston.ZeroCutHyperbolic
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FactorInheritance
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Interfaces
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionGraph
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.FactorInheritance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.Interfaces
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.SphereInstances

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.TorusDecomposition

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)

end DifferentialGeometry.Topology.TorusDecomposition

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem geometrizes_of_rawGraphPresentation_of_inputs (hP : GraphPrimeStructure.{u})
    (hS : DifferentialGeometry.Topology.ThreeManifold.Seifert.SeifertRefinement.{u}) (hT : DifferentialGeometry.Topology.ThreeManifold.Seifert.ClosedTriangleBlockGeometry.{u})
    (hU : DifferentialGeometry.Topology.ThreeManifold.Seifert.GoodBlockUnionGeometry.{u}) (N : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier N)) : Geometrizes N :=
  geometrizes_of_rawGraphPresentation_of_graphPrimeStructure hP
    (DifferentialGeometry.Topology.ThreeManifold.Seifert.exists_geometric_decomposition_of_prime_rawGraphPresentation_of_inputs hS hT hU)
    N G

theorem geometrizes_of_rawGraphPresentation_of_factorInheritance_of_inputs
    (hF : RawPresentationFactorInheritance.{u}) (hS : DifferentialGeometry.Topology.ThreeManifold.Seifert.SeifertRefinement.{u})
    (hT : DifferentialGeometry.Topology.ThreeManifold.Seifert.ClosedTriangleBlockGeometry.{u})
    (hU : DifferentialGeometry.Topology.ThreeManifold.Seifert.GoodBlockUnionGeometry.{u}) (N : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier N)) : Geometrizes N :=
  geometrizes_of_rawGraphPresentation_of_inputs (graphPrimeStructure_of_factorInheritance hF)
    hS hT hU N G

end DifferentialGeometry.Topology.ThreeManifold
