module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.FactorInheritance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.Interfaces

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.TorusDecomposition

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)

end DifferentialGeometry.Topology.TorusDecomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization

universe u

theorem geometrizes_of_rawGraphPresentation_of_inputs (hP : GraphPrimeStructure.{u})
    (hS : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SeifertRefinement.{u}) (hT : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleBlockGeometry.{u})
    (hU : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.GoodBlockUnionGeometry.{u}) (N : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier N)) : Geometrizes N :=
  GraphManifold.geometrizes_of_rawGraphPresentation_of_graphPrimeStructure hP
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.exists_geometric_decomposition_of_prime_rawGraphPresentation_of_inputs hS hT hU)
    N G

theorem geometrizes_of_rawGraphPresentation_of_factorInheritance_of_inputs
    (hF : RawPresentationFactorInheritance.{u}) (hS : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SeifertRefinement.{u})
    (hT : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleBlockGeometry.{u})
    (hU : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.GoodBlockUnionGeometry.{u}) (N : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier N)) : Geometrizes N :=
  geometrizes_of_rawGraphPresentation_of_inputs (GraphManifold.graphPrimeStructure_of_factorInheritance hF)
    hS hT hU N G

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
