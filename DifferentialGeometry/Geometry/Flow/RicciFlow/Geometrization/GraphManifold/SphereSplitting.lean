module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.Existence

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
universe u

theorem sphere_split_of_rawGraphPresentation
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier M)) : Nonempty (PrimeDecomposition M) := by
  let _ := G
  exact exists_primeDecomposition M

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
